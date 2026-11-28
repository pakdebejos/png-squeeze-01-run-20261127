// png-squeeze-01-run-20261127 entry.
// Strategy is selected by VARIANT ('a' | 'b' | 'c'); see the README in each variant dir.
// Common pipeline (all variants): decode the stored RGBA PNG, reduce the colour form
// (palette type 3 when <= 256 colours, grey type 0 / grey+alpha type 4 when every pixel
// is grey, RGB type 2 / RGBA type 6 otherwise, tRNS key when a single fully transparent
// value exists), choose per-row PNG filters, deflate, and write the smallest PNG.
// Only Node built-ins are used; no network, no clock, no randomness: fully deterministic.
// Decoder/encoder pieces are adapted from the kit's own png.mjs (MIT, make.fun).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { constants as zconst, deflateSync, inflateSync } from 'node:zlib';

const VARIANT = 'c';

// ---------------------------------------------------------------- CRC-32
const CRC_TABLE = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();
function crc32(bytes, start, end) {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}
function adler32(bytes) {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

// ---------------------------------------------------------------- PNG decode
const SIG = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);
const CHANS = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };
function paeth(a, b, c) {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}
// Decode any 8-bit non-interlaced PNG of colour type 0/2/3/4/6 to RGBA.
function decodePng(bytes) {
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = SIG.length;
  let header = null;
  let palette = null;
  let trns = null;
  const idat = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended) throw new Error('bytes after IEND');
    const len = view.getUint32(at);
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) throw new Error(type + ' CRC');
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      header = { width: view.getUint32(0), height: view.getUint32(4), colourType: data[9] };
      // (re-read from the chunk's own view: data is a subarray, use its DataView)
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header.width = dv.getUint32(0);
      header.height = dv.getUint32(4);
      header.colourType = data[9];
    } else if (type === 'PLTE') palette = data;
    else if (type === 'tRNS') trns = data;
    else if (type === 'IDAT') idat.push(data);
    else if (type === 'IEND') ended = true;
    else throw new Error('unexpected chunk ' + type);
  }
  const { width, height, colourType } = header;
  const bpp = CHANS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  const raw = inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 });
  if (raw.length !== expected) throw new Error('inflate length ' + raw.length + ' != ' + expected);
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else if (ft === 4) {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    } else throw new Error('filter ' + ft);
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { width, height, rgba };
}

// ---------------------------------------------------------------- PNG encode
const ascii = (s) => Uint8Array.from(s, (ch) => ch.charCodeAt(0));
function pngOf(chunks) {
  let size = SIG.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIG, 0);
  let at = SIG.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}
function ihdrOf(width, height, colourType) {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}
function pngOfForm(width, height, form, idat) {
  const chunks = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

// ---------------------------------------------------------------- analysis
function wordsOf(rgba) {
  const at = rgba.byteOffset % 4 === 0 ? rgba : rgba.slice();
  return new Uint32Array(at.buffer, at.byteOffset, at.length >>> 2);
}
function analyse(rgba) {
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  let opaque = true;
  let grey = true;
  const counts = new Map();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    if (rgba[d + 3] !== 255) opaque = false;
    if (rgba[d] !== rgba[d + 1] || rgba[d] !== rgba[d + 2]) grey = false;
    if (!many) {
      const c = u32[i];
      const k = counts.get(c);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(c, 1);
      } else counts.set(c, k + 1);
    }
  }
  const colours = many
    ? null
    : [...counts.keys()].map((c) => {
        const b = new Uint8Array(Uint32Array.of(c).buffer);
        return { rgba: [b[0], b[1], b[2], b[3]], word: c, count: counts.get(c) };
      });
  return { opaque, grey, colours };
}
function transparentKey(rgba, grey) {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}
function samplesOf(rgba, ct) {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}
function paletteOrder(colours, order) {
  const lum = (c) => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lum(x) - lum(y) || x.word - y.word;
    return y.count - x.count || x.word - y.word;
  });
}
function paletteForm(rgba, colours, order) {
  const entries = paletteOrder(colours, order);
  const index = new Map(entries.map((c, i) => [c.word, i]));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const u32 = wordsOf(rgba);
  const indices = new Uint8Array(n);
  for (let i = 0; i < n; i++) indices[i] = index.get(u32[i]);
  return { colourType: 3, bpp: 1, samples: indices, plte, trns };
}
// The forms an image can be written in (mirrors the kit's scale.mjs formsOf).
function formsOf(rgba) {
  const { opaque, grey, colours } = analyse(rgba);
  const forms = [];
  if (colours !== null) {
    forms.push(paletteForm(rgba, colours, 'count'));
    forms.push(paletteForm(rgba, colours, 'luminance'));
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct;
  let trns = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct];
  forms.push({ colourType: ct, bpp, samples: samplesOf(rgba, ct), plte: null, trns });
  return forms;
}
const chunkBytes = (form) => (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

// ---------------------------------------------------------------- filters
function filterRow(type, cur, prev, bpp, out) {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}
function signedSum(row) {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}
const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;
/** The fewest-distinct-pairs heuristic's cost: distinct pairs of neighbouring bytes in a row. */
function pairsOf(row, seen, stamp) {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}
// Filter an image's samples. choice: a fixed type 0-4, 'minsum' (least signed sum per row),
// or 'brute' (per row, the filter whose row compresses smallest at zlib level 4 after
// the 32 KiB written before it — the kit scale.mjs brute-force rule).
function filtered(samples, width, height, bpp, choice) {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------- custom deflate (variant C)
// Lazy-match LZ77 tokeniser + optimal dynamic-Huffman encoder (zopfli-style, in pure JS).
// A block is one dynamic (or fixed) Huffman block; the stream is split into blocks of at
// most `blockBytes` input bytes and the best block size wins. Output is a raw deflate
// stream; wrapDeflate adds the zlib header and Adler-32.
const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
const LEN_CODE = new Uint8Array(259);
const DIST_CODE = new Uint16Array(32769);
for (let c = 0; c < 29; c++) {
  const span = 1 << LEN_EXTRA[c];
  for (let l = LEN_BASE[c]; l < LEN_BASE[c] + span && l <= 258; l++) LEN_CODE[l] = c;
}
for (let c = 0; c < 30; c++) {
  const span = 1 << DIST_EXTRA[c];
  for (let d = DIST_BASE[c]; d < DIST_BASE[c] + span && d <= 32768; d++) DIST_CODE[d] = c;
}
const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

class BitWriter {
  constructor() {
    this.bytes = [];
    this.acc = 0;
    this.nbits = 0;
  }
  write(value, count) {
    this.acc = (this.acc | ((value & ((1 << count) - 1)) << this.nbits)) >>> 0;
    this.nbits += count;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  align() {
    if (this.nbits > 0) {
      this.bytes.push(this.acc & 0xff);
      this.acc = 0;
      this.nbits = 0;
    }
  }
  result() {
    this.align();
    return Uint8Array.from(this.bytes);
  }
}
function reverseBits(code, len) {
  let r = 0;
  for (let i = 0; i < len; i++) {
    r = (r << 1) | (code & 1);
    code >>>= 1;
  }
  return r;
}
// Optimal code lengths (max `maxBits`) for frequencies `freq` (array-like, length n):
// two-queue Huffman construction, then cap over-long codes at maxBits and repair the
// Kraft sum by lengthening the longest short codes. Returns Uint8Array lengths.
function buildLengths(freq, maxBits) {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  const syms = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  syms.sort((a, b) => freq[a] - freq[b] || a - b);
  // Nodes: leaves are syms[i]; internal nodes appended in creation order (non-decreasing freq).
  const nodeFreq = [];
  const nodeLeft = [];
  const nodeRight = [];
  const nodeSym = [];
  for (const s of syms) {
    nodeFreq.push(freq[s]);
    nodeLeft.push(-1);
    nodeRight.push(-1);
    nodeSym.push(s);
  }
  let q1 = 0; // next leaf
  const q2 = []; // internal node ids, in creation order
  let q2i = 0;
  const take = () => {
    const f1 = q1 < syms.length ? nodeFreq[q1] : Infinity;
    const f2 = q2i < q2.length ? nodeFreq[q2[q2i]] : Infinity;
    if (f1 <= f2) return q1++;
    return q2[q2i++];
  };
  let root = -1;
  const total = syms.length;
  for (let m = 0; m < total - 1; m++) {
    const a = take();
    const b = take();
    const id = nodeFreq.length;
    nodeFreq.push(nodeFreq[a] + nodeFreq[b]);
    nodeLeft.push(a);
    nodeRight.push(b);
    nodeSym.push(-1);
    q2.push(id);
    root = id;
  }
  const depth = new Int32Array(nodeFreq.length);
  const stack = [root];
  depth[root] = 0;
  while (stack.length > 0) {
    const id = stack.pop();
    const d = depth[id] + 1;
    if (nodeLeft[id] >= 0) {
      depth[nodeLeft[id]] = d;
      depth[nodeRight[id]] = d;
      stack.push(nodeLeft[id], nodeRight[id]);
    }
  }
  for (let i = 0; i < syms.length; i++) lengths[syms[i]] = depth[i];
  let maxLen = 0;
  for (const s of syms) if (lengths[s] > maxLen) maxLen = lengths[s];
  if (maxLen <= maxBits) return lengths;
  // Length-limit (zlib's gen_bitlen overflow fix): cap at maxBits, then repair the length
  // counts so the code is complete (Kraft exactly 1). Overflow counts ALL tree nodes deeper
  // than maxBits, leaves and internal: each depth-maxBits-rooted subtree contributes
  // 2^-maxBits of Kraft over its leaves, so each fix step removes exactly the capped excess.
  const bl = new Array(maxBits + 1).fill(0);
  let overflow = 0;
  for (let id = 0; id < nodeFreq.length; id++) if (depth[id] > maxBits) overflow++;
  for (const s of syms) {
    const l = Math.min(lengths[s], maxBits);
    lengths[s] = l;
    bl[l]++;
  }
  while (overflow > 0) {
    let bits = maxBits - 1;
    while (bits > 0 && bl[bits] === 0) bits--;
    bl[bits]--; // move one leaf down the tree
    bl[bits + 1] += 2; // move one overflow item as its brother
    bl[maxBits]--;
    overflow -= 2;
  }
  // Reassign lengths: least frequent symbols get the longest lengths.
  const lens = [];
  for (let l = maxBits; l >= 1; l--) for (let k = 0; k < bl[l]; k++) lens.push(l);
  const byFreq = [...syms].sort((a, b) => freq[a] - freq[b] || a - b);
  for (let i = 0; i < byFreq.length; i++) lengths[byFreq[i]] = lens[i];
  return lengths;
}
// Canonical Huffman codes from lengths: { code: Uint32Array (MSB-first), rev: Uint32Array }.
function canonical(lengths) {
  const n = lengths.length;
  const code = new Uint32Array(n);
  const rev = new Uint32Array(n);
  let maxLen = 0;
  for (let i = 0; i < n; i++) if (lengths[i] > maxLen) maxLen = lengths[i];
  const blCount = new Array(maxLen + 1).fill(0);
  for (let i = 0; i < n; i++) if (lengths[i] > 0) blCount[lengths[i]]++;
  const next = new Array(maxLen + 1).fill(0);
  let c = 0;
  for (let l = 1; l <= maxLen; l++) {
    c = (c + blCount[l - 1]) << 1;
    next[l] = c;
  }
  for (let s = 0; s < n; s++) {
    const l = lengths[s];
    if (l === 0) continue;
    code[s] = next[l]++;
    rev[s] = reverseBits(code[s], l);
  }
  return { code, rev, len: lengths };
}
// Fixed Huffman codes (RFC 1951 §3.2.6).
const FIXED_LITLEN_LEN = new Uint8Array(288);
const FIXED_DIST_LEN = new Uint8Array(30);
for (let s = 0; s < 288; s++) FIXED_LITLEN_LEN[s] = s < 144 ? 8 : s < 256 ? 9 : s < 280 ? 7 : 8;
for (let s = 0; s < 30; s++) FIXED_DIST_LEN[s] = 5;
const FIXED_LITLEN = canonical(FIXED_LITLEN_LEN);
const FIXED_DIST = canonical(FIXED_DIST_LEN);

// Lazy-match LZ77 tokeniser. Returns { kind: Uint8Array (0 literal, 1 match),
// lit: Uint8Array, len: Uint16Array, dist: Uint16Array, pos: Uint32Array (input offset
// of each token) }.
const MAX_CHAIN = 4096;
const NICE_LEN = 258;
const GOOD_LEN = 32;
function tokenize(data) {
  const n = data.length;
  const HASH_BITS = 15;
  const HASH_SIZE = 1 << HASH_BITS;
  const HASH_MASK = HASH_SIZE - 1;
  const head = new Int32Array(HASH_SIZE).fill(-1);
  const prev = new Int32Array(n);
  const hashAt = (i) => (Math.imul((data[i] << 16) | (data[i + 1] << 8) | data[i + 2], 2654435761) >>> (32 - HASH_BITS)) & HASH_MASK;
  const kind = [];
  const lit = [];
  const tlen = [];
  const tdist = [];
  const pos = [];
  const insert = (i) => {
    const h = hashAt(i);
    prev[i] = head[h];
    head[h] = i;
  };
  const findMatch = (i, chainLimit) => {
    const maxLen = Math.min(258, n - i);
    if (maxLen < 3) return [0, 0];
    let bestLen = 0;
    let bestDist = 0;
    let c = head[hashAt(i)];
    const limit = Math.max(0, i - 32768);
    let chain = chainLimit;
    while (c >= limit && chain-- > 0) {
      // Quick reject on the bytes that usually differ first.
      if (data[c + bestLen] === data[i + bestLen] && data[c] === data[i]) {
        let l = 0;
        while (l < maxLen && data[c + l] === data[i + l]) l++;
        if (l > bestLen) {
          bestLen = l;
          bestDist = i - c;
          if (l >= NICE_LEN) break;
        }
      }
      c = prev[c];
    }
    return [bestLen, bestDist];
  };
  let i = 0;
  while (i < n) {
    let len = 0;
    let dist = 0;
    if (i + 2 < n) {
      [len, dist] = findMatch(i, MAX_CHAIN);
      insert(i);
      if (len >= 3 && len < 258 && i + 3 < n) {
        const [len2] = findMatch(i + 1, MAX_CHAIN);
        if (len2 > len) {
          kind.push(0);
          lit.push(data[i]);
          tlen.push(0);
          tdist.push(0);
          pos.push(i);
          i++;
          continue;
        }
      }
    }
    if (len >= 3) {
      kind.push(1);
      lit.push(0);
      tlen.push(len);
      tdist.push(dist);
      pos.push(i);
      for (let j = i + 1; j < i + len && j + 2 < n; j++) insert(j);
      i += len;
    } else {
      kind.push(0);
      lit.push(data[i]);
      tlen.push(0);
      tdist.push(0);
      pos.push(i);
      i++;
    }
  }
  return {
    kind: Uint8Array.from(kind),
    lit: Uint8Array.from(lit),
    len: Uint16Array.from(tlen),
    dist: Uint16Array.from(tdist),
    pos: Uint32Array.from(pos),
    count: kind.length,
  };
}

// RLE a code-length sequence into (symbol, extra value, extra bit count) items, per RFC 1951.
function rleLengths(seq) {
  const items = [];
  let i = 0;
  while (i < seq.length) {
    const v = seq[i];
    let r = 1;
    while (i + r < seq.length && seq[i + r] === v) r++;
    const run = r;
    if (v === 0) {
      while (r >= 11) {
        const take = Math.min(r, 138);
        items.push([18, take - 11, 7]);
        r -= take;
      }
      if (r >= 3) {
        items.push([17, r - 3, 3]);
        r = 0;
      }
      while (r-- > 0) items.push([0, 0, 0]);
    } else {
      items.push([v, 0, 0]);
      r--;
      while (r >= 3) {
        const take = Math.min(r, 6);
        items.push([16, take - 3, 2]);
        r -= take;
      }
      while (r-- > 0) items.push([v, 0, 0]);
    }
    i += run;
  }
  return items;
}

// Bit cost of a block's tokens under given (litLen, distLen) code lengths.
function blockTokenBits(tok, t0, t1, litLen, distLen) {
  let bits = 0;
  for (let t = t0; t < t1; t++) {
    if (tok.kind[t] === 0) bits += litLen[tok.lit[t]];
    else {
      const lc = LEN_CODE[tok.len[t]];
      const dc = DIST_CODE[tok.dist[t]];
      bits += litLen[257 + lc] + LEN_EXTRA[lc] + distLen[dc] + DIST_EXTRA[dc];
    }
  }
  return bits + litLen[256];
}
// Encode tokens [t0, t1) as one block (dynamic or fixed Huffman, whichever is smaller).
function encodeBlock(bw, tok, t0, t1, last) {
  const litFreq = new Uint32Array(288);
  const distFreq = new Uint32Array(30);
  for (let t = t0; t < t1; t++) {
    if (tok.kind[t] === 0) litFreq[tok.lit[t]]++;
    else {
      litFreq[257 + LEN_CODE[tok.len[t]]]++;
      distFreq[DIST_CODE[tok.dist[t]]]++;
    }
  }
  litFreq[256]++;
  let distTotal = 0;
  for (let d = 0; d < 30; d++) distTotal += distFreq[d];
  if (distTotal === 0) {
    distFreq[0] = 1;
    distFreq[1] = 1;
  } else {
    let nz = 0;
    let only = -1;
    for (let d = 0; d < 30; d++) if (distFreq[d] > 0) { nz++; only = d; }
    if (nz === 1) distFreq[only === 0 ? 1 : 0] = 1;
  }
  const litLen = buildLengths(litFreq, 15);
  const distLen = buildLengths(distFreq, 15);
  let hlit = 257;
  for (let s = 287; s >= 257; s--) if (litLen[s] > 0) { hlit = s + 1; break; }
  let hdist = 1;
  for (let s = 29; s >= 1; s--) if (distLen[s] > 0) { hdist = s + 1; break; }
  const seq = new Uint8Array(hlit + hdist);
  seq.set(litLen.subarray(0, hlit), 0);
  seq.set(distLen.subarray(0, hdist), hlit);
  const items = rleLengths(seq);
  const clFreq = new Uint32Array(19);
  for (const [s] of items) clFreq[s]++;
  let clNz = 0;
  for (let s = 0; s < 19; s++) if (clFreq[s] > 0) clNz++;
  if (clNz === 0) clFreq[0] = 1;
  else if (clNz === 1) {
    // Guarantee at least two code-length symbols so the CL code is never a single code.
    clFreq[clFreq[0] > 0 ? 1 : 0] = 1;
  }
  const clLen = buildLengths(clFreq, 7);
  let hclen = 4;
  for (let k = 18; k >= 4; k--) if (clLen[CL_ORDER[k]] > 0) { hclen = k + 1; break; }
  const clCode = canonical(clLen);
  let dynBits = 3 + 5 + 5 + 4 + hclen * 3;
  for (const [s, , eb] of items) dynBits += clLen[s] + eb;
  dynBits += blockTokenBits(tok, t0, t1, litLen, distLen);
  const fixedBits = 3 + blockTokenBits(tok, t0, t1, FIXED_LITLEN_LEN, FIXED_DIST_LEN);
  if (fixedBits <= dynBits) {
    bw.write(last ? 1 : 0, 1);
    bw.write(1, 2); // BTYPE 01 fixed
    writeTokens(bw, tok, t0, t1, FIXED_LITLEN, FIXED_DIST);
    return;
  }
  const litCode = canonical(litLen);
  const distCode = canonical(distLen);
  bw.write(last ? 1 : 0, 1);
  bw.write(2, 2); // BTYPE 10 dynamic
  bw.write(hlit - 257, 5);
  bw.write(hdist - 1, 5);
  bw.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) bw.write(clLen[CL_ORDER[k]], 3);
  for (const [s, extra, eb] of items) {
    bw.write(clCode.rev[s], clLen[s]);
    if (eb > 0) bw.write(extra, eb);
  }
  writeTokens(bw, tok, t0, t1, litCode, distCode);
}
function writeTokens(bw, tok, t0, t1, litCode, distCode) {
  const ll = litCode.len;
  const dl = distCode.len;
  for (let t = t0; t < t1; t++) {
    if (tok.kind[t] === 0) {
      const s = tok.lit[t];
      bw.write(litCode.rev[s], ll[s]);
    } else {
      const lc = LEN_CODE[tok.len[t]];
      const dc = DIST_CODE[tok.dist[t]];
      const ls = 257 + lc;
      bw.write(litCode.rev[ls], ll[ls]);
      if (LEN_EXTRA[lc] > 0) bw.write(tok.len[t] - LEN_BASE[lc], LEN_EXTRA[lc]);
      bw.write(distCode.rev[dc], dl[dc]);
      if (DIST_EXTRA[dc] > 0) bw.write(tok.dist[t] - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  bw.write(litCode.rev[256], ll[256]); // end of block
}

// Custom deflate of `data`: tokenise once, then encode with several block sizes and keep
// the smallest raw deflate stream. Returns null when tokenisation yields nothing useful.
function deflateCustom(data) {
  const tok = tokenize(data);
  if (tok.count === 0) return null;
  let best = null;
  for (const blockBytes of [65536, 131072, 262144, 524288, Infinity]) {
    const bw = new BitWriter();
    // Split tokens into blocks of at most blockBytes input bytes.
    let t0 = 0;
    while (t0 < tok.count) {
      const startPos = tok.pos[t0];
      let t1 = t0 + 1;
      while (t1 < tok.count && tok.pos[t1] - startPos < blockBytes) t1++;
      const last = t1 === tok.count;
      encodeBlock(bw, tok, t0, t1, last);
      t0 = t1;
    }
    const out = bw.result();
    if (best === null || out.length < best.length) best = out;
  }
  return best;
}
// Wrap a raw deflate stream in a zlib stream (header for max compression + Adler-32).
function wrapDeflate(raw, data) {
  const out = new Uint8Array(raw.length + 6);
  out[0] = 0x78;
  out[1] = 0xda;
  out.set(raw, 2);
  new DataView(out.buffer).setUint32(raw.length + 2, adler32(data));
  return out;
}

// ---------------------------------------------------------------- zlib deflate settings tried by variant B
const ZLIB_TRIES_B = [
  { level: 9, memLevel: 9, strategy: zconst.Z_DEFAULT_STRATEGY },
  { level: 9, memLevel: 9, strategy: zconst.Z_FILTERED },
  { level: 9, memLevel: 8, strategy: zconst.Z_DEFAULT_STRATEGY },
  { level: 6, memLevel: 9, strategy: zconst.Z_DEFAULT_STRATEGY },
];
const ZLIB_L9 = { level: 9, memLevel: 9, strategy: zconst.Z_DEFAULT_STRATEGY };
const ZLIB_L6 = { level: 6, memLevel: 8, strategy: zconst.Z_DEFAULT_STRATEGY };

// Encode one image. Returns the PNG bytes.
function encodeImage(rgba, width, height) {
  const forms = formsOf(rgba);
  let best = null; // { png, bytes }
  for (const form of forms) {
    const chunks = chunkBytes(form);
    if (VARIANT === 'b') {
      // B: fast minsum filters; try several zlib settings, keep the smallest.
      const data = filtered(form.samples, width, height, form.bpp, 'minsum');
      for (const opts of ZLIB_TRIES_B) {
        const z = deflateSync(data, opts);
        const bytes = z.length + chunks;
        if (best === null || bytes < best.bytes) best = { png: pngOfForm(width, height, form, z), bytes };
      }
      continue;
    }
    // A and C: screen filter choices at zlib level 6 (fixed 0/1/2/3/4, minsum, pairs, brute),
    // keep the smallest; then deflate the winner.
    let win = null; // { data, bytes }
    const choices = [0, 1, 2, 3, 4, 'minsum', 'pairs', 'brute'];
    for (const choice of choices) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const z = deflateSync(data, ZLIB_L6);
      const bytes = z.length + chunks;
      if (win === null || bytes < win.bytes) win = { data, bytes };
    }
    // The best zlib stream for the winner: level 9 sometimes loses to level 6, so try both.
    const bestZlib = (data) => {
      let bestZ = null;
      for (const opts of [ZLIB_L9, ZLIB_L6]) {
        const z = deflateSync(data, opts);
        if (bestZ === null || z.length < bestZ.length) bestZ = z;
      }
      return bestZ;
    };
    if (VARIANT === 'a') {
      const z = bestZlib(win.data);
      const bytes = z.length + chunks;
      if (best === null || bytes < best.bytes) best = { png: pngOfForm(width, height, form, z), bytes };
    } else {
      // C: custom optimal-parse deflate vs the best zlib stream, keep the smaller.
      // The custom stream is verified by re-inflating before it is trusted.
      const z9 = bestZlib(win.data);
      let idat = z9;
      let bytes = z9.length + chunks;
      const raw = deflateCustom(win.data);
      if (raw !== null) {
        const wrapped = wrapDeflate(raw, win.data);
        let ok = false;
        try {
          const back = inflateSync(wrapped);
          ok = back.length === win.data.length && back.equals(win.data);
        } catch {
          ok = false;
        }
        if (ok && wrapped.length + chunks < bytes) {
          idat = wrapped;
          bytes = wrapped.length + chunks;
        }
      }
      if (best === null || bytes < best.bytes) best = { png: pngOfForm(width, height, form, idat), bytes };
    }
  }
  return best.png;
}

// ---------------------------------------------------------------- main
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), encodeImage(image.rgba, image.width, image.height));
}

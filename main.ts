// Rubik's Cube solver — a two-phase (Kociemba-style) search, written for
// make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty.
// Node 22, no dependencies, no network, no clock: every search is cut off
// by a fixed node budget, so two runs on the same set are byte-identical.
//
// How it works, in brief:
//   * The cube is kept as cubies (corner permutation + orientation, edge
//     permutation + orientation), parsed from the 54-letter facelet string.
//   * Phase 1 drives the cube into the subgroup G1 (all corners and edges
//     oriented, the four middle-slice edges back on the middle slice) with
//     an iterative-deepening DFS over all 18 moves, guided by pruning
//     tables over (twist, slice) and (flip, slice).
//   * Phase 2 finishes inside G1 with the ten moves U/U2/U'/D/D2/D'/R2/L2/
//     F2/B2, guided by pruning tables over (corner perm, slice perm) and
//     (UD-edge perm, slice perm).
//   * Every phase-1 node that lands in G1 is tried in phase 2; the shortest
//     total solution found within the node budgets wins. All lookup tables
//     are built from scratch at startup (about a second).
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ cube model

const FACES = 'URFDLB';

// The six clockwise face turns, as cubie maps. For a turn T, the cubie that
// ends up in slot `to` comes from slot T.cp[to] (corners) / T.ep[to] (edges),
// picking up the orientation delta T.co[to] / T.eo[to] on the way.
const TURNS = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2],
    ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0],
    ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0],
    ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1],
    ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

// Corner slots URF UFL ULB UBR DFR DLF DBL DRB; edge slots
// UR UF UL UB DR DF DL DB FR FL BL BR. Facelet indices (0-based) of each
// cubie in Kociemba's 54-letter string, faces U R F D L B, nine each.
const CORNER_FACELETS = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELETS = [
  [5, 10], [7, 19], [3, 37], [1, 46],
  [32, 16], [28, 25], [30, 43], [34, 52],
  [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLORS = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLORS = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function freshCube() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7],
    co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
    eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// Applies one clockwise quarter turn of face `f` to the cube in place.
function turnFace(c, f) {
  const t = TURNS[f];
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let to = 0; to < 8; to++) {
    cp[to] = c.cp[t.cp[to]];
    co[to] = (c.co[t.cp[to]] + t.co[to]) % 3;
  }
  for (let to = 0; to < 12; to++) {
    ep[to] = c.ep[t.ep[to]];
    eo[to] = (c.eo[t.ep[to]] + t.eo[to]) % 2;
  }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}

// Move number m = face * 3 + power (0 quarter, 1 half, 2 counter-quarter).
const moveName = (m) => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const moveInverse = (m) => ((m / 3) | 0) * 3 + ((2 - (m % 3) + 3) % 3);

// Applies move m to the cube in place.
function applyMove(c, m) {
  const f = (m / 3) | 0;
  const times = (m % 3) + 1;
  for (let k = 0; k < times; k++) turnFace(c, f);
}

// The facelet string of a cubie state (inverse of parseFacelets).
function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) {
    for (let n = 0; n < 3; n++) {
      out[CORNER_FACELETS[i][(n + c.co[i]) % 3]] = CORNER_COLORS[c.cp[i]][n];
    }
  }
  for (let i = 0; i < 12; i++) {
    for (let n = 0; n < 2; n++) {
      out[EDGE_FACELETS[i][(n + c.eo[i]) % 2]] = EDGE_COLORS[c.ep[i]][n];
    }
  }
  return out.join('');
}

// Parses a 54-letter facelet string into cubies, or null when no cube
// could produce it. Verifies itself with a round trip.
function parseFacelets(s) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = freshCube();
  const seenC = new Set();
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELETS[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const key = s[fl[ori]] + s[fl[(ori + 1) % 3]] + s[fl[(ori + 2) % 3]];
    const j = CORNER_COLORS.indexOf(key);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set();
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELETS[i];
    const a = s[fl[0]];
    const b = s[fl[1]];
    let j = EDGE_COLORS.indexOf(a + b);
    let o = 0;
    if (j < 0) {
      j = EDGE_COLORS.indexOf(b + a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}

// ------------------------------------------------------------------ combinatorics

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
// Binomial coefficients C(n, k) for n <= 12, built by Pascal's rule.
const BINOM = Array.from({ length: 13 }, () => new Array(13).fill(0));
for (let n = 0; n <= 12; n++) {
  BINOM[n][0] = 1;
  BINOM[n][n] = 1;
  for (let k = 1; k < n; k++) BINOM[n][k] = BINOM[n - 1][k - 1] + BINOM[n - 1][k];
}
const Cnk = (n, k) => (k < 0 || k > n ? 0 : BINOM[n][k]);

// Lehmer (factorial number system) rank of a permutation of 0..n-1.
function permRank(a) {
  const n = a.length;
  let r = 0;
  for (let i = 0; i < n; i++) {
    let smaller = 0;
    for (let j = i + 1; j < n; j++) if (a[j] < a[i]) smaller++;
    r = r * (n - i) + smaller;
  }
  return r;
}

// Inverse of permRank: writes the permutation of 0..n-1 with rank r into out.
function permUnrank(r, n, out) {
  const avail = [];
  for (let i = 0; i < n; i++) avail.push(i);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (r / f) | 0;
    out[i] = avail.splice(q, 1)[0];
    r -= q * f;
  }
}

// ------------------------------------------------------------------ coordinates

// Corner twist: base-3 number of co[0..6] (co[7] follows from the sum).
function twistOf(co) {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + co[i];
  return v;
}
function setTwist(co, t) {
  let parity = 0;
  for (let i = 6; i >= 0; i--) {
    co[i] = t % 3;
    t = (t / 3) | 0;
    parity += co[i];
  }
  co[7] = (3 - (parity % 3)) % 3;
}

// Edge flip: base-2 number of eo[0..10] (eo[11] follows from the parity).
function flipOf(eo) {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + eo[i];
  return v;
}
function setFlip(eo, f) {
  let parity = 0;
  for (let i = 10; i >= 0; i--) {
    eo[i] = f % 2;
    f = (f / 2) | 0;
    parity += eo[i];
  }
  eo[11] = (2 - (parity % 2)) % 2;
}

// Slice coordinate: which four of the twelve edge slots hold the middle-slice
// edges (FR FL BL BR, cubies 8..11). Ranked colex from the bottom end of the
// slots, so the solved cube — slice edges in slots 8, 9, 10, 11 — ranks 0.
function sliceOf(ep) {
  const q = [];
  for (let s = 11; s >= 0; s--) if (ep[s] >= 8) q.push(11 - s);
  return Cnk(q[0], 1) + Cnk(q[1], 2) + Cnk(q[2], 3) + Cnk(q[3], 4);
}
function setSlice(ep, r) {
  const q = [0, 0, 0, 0];
  for (let j = 3; j >= 0; j--) {
    let v = j;
    while (Cnk(v + 1, j + 1) <= r) v++;
    q[j] = v;
    r -= Cnk(v, j + 1);
  }
  const slots = q.map((v) => 11 - v).sort((a, b) => a - b);
  let nextUd = 0;
  let nextSlice = 0;
  for (let s = 0; s < 12; s++) {
    if (nextSlice < 4 && s === slots[nextSlice]) {
      ep[s] = 8 + nextSlice;
      nextSlice++;
    } else {
      ep[s] = nextUd;
      nextUd++;
    }
  }
}

// Corner permutation: Lehmer rank of cp (0..40319).
const cornerPermOf = (cp) => permRank(cp);
// UD-edge permutation: Lehmer rank of the eight non-slice edges in slots 0..7.
// Only meaningful inside G1, where those slots hold exactly cubies 0..7.
function udEdgePermOf(ep) {
  let r = 0;
  for (let i = 0; i < 8; i++) {
    let smaller = 0;
    for (let j = i + 1; j < 8; j++) if (ep[j] < ep[i]) smaller++;
    r = r * (8 - i) + smaller;
  }
  return r;
}
// Slice permutation: Lehmer rank of the four slice edges in slots 8..11.
// Only meaningful inside G1.
function slicePermOf(ep) {
  let r = 0;
  for (let i = 0; i < 4; i++) {
    let smaller = 0;
    for (let j = i + 1; j < 4; j++) if (ep[8 + j] < ep[8 + i]) smaller++;
    r = r * (4 - i) + smaller;
  }
  return r;
}

// ------------------------------------------------------------------ move tables

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_SLICE = 495;
const N_CORN = 40320;
const N_UDEDGE = 40320;
const N_SPERM = 24;

// Phase 2's moves: U U2 U' D D2 D' R2 L2 F2 B2.
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;

// The moves allowed after a move of face `last` (6 = start of a search):
// never the same face twice running, and of an opposite pair only one
// order (U before D, R before L, F before B) — the other order would only
// duplicate the same positions.
function allowedMoves(moves) {
  const out = [];
  for (let last = 0; last <= 6; last++) {
    const list = [];
    for (const m of moves) {
      const f = (m / 3) | 0;
      if (last === 6 || (f !== last && f !== last - 3)) list.push(m);
    }
    out.push(list);
  }
  return out;
}
const NEXT1 = allowedMoves(Array.from({ length: 18 }, (_, m) => m));
const NEXT2 = allowedMoves(MOVES2);

// The 18 moves as raw cubie permutations: PERM18[m][to] is the slot whose
// cubie moves into slot `to` when move m is applied (derived, not assumed,
// by turning a solved cube once and reading where its cubies went).
const CORNER_PERM18 = [];
const EDGE_PERM18 = [];
{
  for (let m = 0; m < 18; m++) {
    const c = freshCube();
    applyMove(c, m);
    CORNER_PERM18.push(c.cp.slice());
    EDGE_PERM18.push(c.ep.slice());
  }
}

let twistTab; // [twist * 18 + move] -> twist
let flipTab; // [flip * 18 + move] -> flip
let sliceTab; // [slice * 18 + move] -> slice
let cornerTab; // [cornerPerm * 18 + move] -> cornerPerm
let udEdgeTab; // [udEdgePerm * 18 + move] -> udEdgePerm (phase-2 moves only)
let slicePermTab; // [slicePerm * 18 + move] -> slicePerm (phase-2 moves only)

// Builds a move table by walking every coordinate value, applying each move
// and reading the coordinate back, then undoing the move to restore state.
function buildMoveTable(size, moves, setCoord, readCoord) {
  const tab = new Int32Array(size * 18);
  const c = freshCube();
  const scratch = new Array(12);
  for (let v = 0; v < size; v++) {
    setCoord(c, v, scratch);
    for (const m of moves) {
      applyMove(c, m);
      tab[v * 18 + m] = readCoord(c);
      applyMove(c, moveInverse(m));
    }
  }
  return tab;
}

function buildTables() {
  twistTab = buildMoveTable(N_TWIST, Array.from({ length: 18 }, (_, m) => m),
    (c, v) => setTwist(c.co, v), (c) => twistOf(c.co));
  flipTab = buildMoveTable(N_FLIP, Array.from({ length: 18 }, (_, m) => m),
    (c, v) => setFlip(c.eo, v), (c) => flipOf(c.eo));
  sliceTab = buildMoveTable(N_SLICE, Array.from({ length: 18 }, (_, m) => m),
    (c, v) => setSlice(c.ep, v), (c) => sliceOf(c.ep));
  cornerTab = buildMoveTable(N_CORN, Array.from({ length: 18 }, (_, m) => m),
    (c, v, s) => { permUnrank(v, 8, s); for (let i = 0; i < 8; i++) c.cp[i] = s[i]; },
    (c) => cornerPermOf(c.cp));
  udEdgeTab = buildMoveTable(N_UDEDGE, MOVES2,
    (c, v, s) => {
      permUnrank(v, 8, s);
      for (let i = 0; i < 8; i++) c.ep[i] = s[i];
      for (let i = 8; i < 12; i++) c.ep[i] = i;
    },
    (c) => udEdgePermOf(c.ep));
  slicePermTab = buildMoveTable(N_SPERM, MOVES2,
    (c, v, s) => {
      permUnrank(v, 4, s);
      for (let i = 0; i < 8; i++) c.ep[i] = i;
      for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + s[i];
    },
    (c) => slicePermOf(c.ep));
}

// ------------------------------------------------------------------ pruning tables

// Breadth-first distances from the solved coordinate, over the given moves.
// `step(i, m)` returns the neighbour coordinate; the table stores the exact
// distance (never overestimates), so it is a safe search heuristic.
function buildPruneSliceTwist() {
  const size = N_TWIST * N_SLICE;
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const tw = (i / N_SLICE) | 0;
    const sl = i % N_SLICE;
    const d = tab[i] + 1;
    const baseT = tw * 18;
    const baseS = sl * 18;
    for (let m = 0; m < 18; m++) {
      const j = twistTab[baseT + m] * N_SLICE + sliceTab[baseS + m];
      if (tab[j] === 255) {
        tab[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return tab;
}

function buildPruneSliceFlip() {
  const size = N_FLIP * N_SLICE;
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const fl = (i / N_SLICE) | 0;
    const sl = i % N_SLICE;
    const d = tab[i] + 1;
    const baseF = fl * 18;
    const baseS = sl * 18;
    for (let m = 0; m < 18; m++) {
      const j = flipTab[baseF + m] * N_SLICE + sliceTab[baseS + m];
      if (tab[j] === 255) {
        tab[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return tab;
}

function buildPruneCornerSlice() {
  const size = N_CORN * N_SPERM;
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const cp = (i / N_SPERM) | 0;
    const sp = i % N_SPERM;
    const d = tab[i] + 1;
    const baseC = cp * 18;
    const baseS = sp * 18;
    for (const m of MOVES2) {
      const j = cornerTab[baseC + m] * N_SPERM + slicePermTab[baseS + m];
      if (tab[j] === 255) {
        tab[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return tab;
}

function buildPruneEdgeSlice() {
  const size = N_UDEDGE * N_SPERM;
  const tab = new Uint8Array(size).fill(255);
  tab[0] = 0;
  const queue = new Int32Array(size);
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const i = queue[head++];
    const ep = (i / N_SPERM) | 0;
    const sp = i % N_SPERM;
    const d = tab[i] + 1;
    const baseE = ep * 18;
    const baseS = sp * 18;
    for (const m of MOVES2) {
      const j = udEdgeTab[baseE + m] * N_SPERM + slicePermTab[baseS + m];
      if (tab[j] === 255) {
        tab[j] = d;
        queue[tail++] = j;
      }
    }
  }
  return tab;
}

let pruneTwist; // [twist * 495 + slice] -> phase-1 moves still needed
let pruneFlip; // [flip * 495 + slice] -> phase-1 moves still needed
let pruneCorner; // [cornerPerm * 24 + slicePerm] -> phase-2 moves still needed
let pruneEdge; // [udEdgePerm * 24 + slicePerm] -> phase-2 moves still needed

function buildPruneTables() {
  pruneTwist = buildPruneSliceTwist();
  pruneFlip = buildPruneSliceFlip();
  pruneCorner = buildPruneCornerSlice();
  pruneEdge = buildPruneEdgeSlice();
}

// ------------------------------------------------------------------ the search

// Fixed work budgets per cube (node counts, never the clock — this is what
// keeps two runs identical). Phase 1 is capped at depth 12, the known
// maximum needed to reach G1; solutions are capped at 22 moves, with a
// 26-move fallback if the first pass finds nothing at all.
const MAX_DEPTH1 = 12;
const MAX_TOTAL = 22;
const FALLBACK_TOTAL = 26;
const BUDGET1 = 40000000;
const BUDGET2 = 10000000;

const cpStack = new Uint8Array((MAX_DEPTH1 + 1) * 8);
const epStack = new Uint8Array((MAX_DEPTH1 + 1) * 12);
const path = new Int8Array(64);

let best; // best solution found so far (array of move numbers), or null
let bestLen;
let nodes1;
let nodes2;
let stopped;

// Phase-1 distance to G1: the larger of the two pruning estimates.
function dist1(tw, fl, sl) {
  const a = pruneFlip[fl * N_SLICE + sl];
  const b = pruneTwist[tw * N_SLICE + sl];
  return a > b ? a : b;
}

// Phase-2 distance to solved, from the G1 coordinates.
function dist2(cp, ep, sp) {
  const a = pruneCorner[cp * N_SPERM + sp];
  const b = pruneEdge[ep * N_SPERM + sp];
  return a > b ? a : b;
}

// Phase-2 DFS from a G1 node: depth is the absolute depth in `path`,
// togo the moves left. Returns true when a solution was found, in which
// case path[0..depth+togo-1]... no — path[0..d1+d2-1] holds the full
// solution and the caller copies it out at once.
function search2(depth, togo, cp, ep, sp, lastFace) {
  if (++nodes2 > BUDGET2) {
    stopped = true;
    return false;
  }
  if (togo === 0) return cp === 0 && ep === 0 && sp === 0;
  if (dist2(cp, ep, sp) > togo) return false;
  const next = NEXT2[lastFace];
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    path[depth] = m;
    if (search2(depth + 1, togo - 1,
      cornerTab[cp * 18 + m], udEdgeTab[ep * 18 + m], slicePermTab[sp * 18 + m],
      (m / 3) | 0)) return true;
    if (stopped) return false;
  }
  return false;
}

// Tries phase 2 from the G1 node at phase-1 depth d1. The phase-1 stack
// holds the full cubie state there, so the G1 coordinates read straight
// off it: the corner permutation, the UD-edge permutation and the slice
// permutation. (Those two edge coordinates are only closed under phase-2
// moves, which is why phase 1 carries the whole edge array instead of
// tracking them through its own move tables.)
function tryPhase2(d1) {
  const cpBase = d1 * 8;
  const epBase = d1 * 12;
  const cp = permRank(Array.from(cpStack.subarray(cpBase, cpBase + 8)));
  const ep = udEdgePermOf(Array.from(epStack.subarray(epBase, epBase + 8)));
  const sp = slicePermOf(Array.from(epStack.subarray(epBase, epBase + 12)));
  const lastFace = d1 === 0 ? 6 : (path[d1 - 1] / 3) | 0;
  const d2min = dist2(cp, ep, sp);
  for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
    if (search2(d1, d2, cp, ep, sp, lastFace)) {
      best = Array.from(path.subarray(0, d1 + d2));
      bestLen = d1 + d2;
      return;
    }
    if (stopped) return;
  }
}

// Phase-1 DFS: iterative deepening to the subgroup G1. Coordinates move by
// table lookup; the cubie arrays ride along on a preallocated stack so a
// G1 node can hand phase 2 its full state.
function search1(depth, togo, tw, fl, sl, lastFace) {
  if (++nodes1 > BUDGET1) {
    stopped = true;
    return;
  }
  if (togo === 0) {
    if (tw === 0 && fl === 0 && sl === 0) {
      // A G1 node reached by a phase-2 move was already covered by the
      // parent node's phase-2 attempt, so only try from other moves.
      if (depth === 0 || !IN_MOVES2[path[depth - 1]]) tryPhase2(depth);
    }
    return;
  }
  if (dist1(tw, fl, sl) > togo) return;
  const next = NEXT1[lastFace];
  const cpBase = depth * 8;
  const epBase = depth * 12;
  for (let k = 0; k < next.length; k++) {
    const m = next[k];
    const ntw = twistTab[tw * 18 + m];
    const nfl = flipTab[fl * 18 + m];
    const nsl = sliceTab[sl * 18 + m];
    const cpPerm = CORNER_PERM18[m];
    const epPerm = EDGE_PERM18[m];
    for (let t = 0; t < 8; t++) cpStack[cpBase + 8 + t] = cpStack[cpBase + cpPerm[t]];
    for (let t = 0; t < 12; t++) epStack[epBase + 12 + t] = epStack[epBase + epPerm[t]];
    path[depth] = m;
    search1(depth + 1, togo - 1, ntw, nfl, nsl, (m / 3) | 0);
    if (stopped) return;
  }
}

// Solves one parsed cube: the shortest solution within the budgets, or an
// empty array when none was found (still a well-formed answer).
function solveCube(cube) {
  if (cube.cp.every((v, i) => v === i) && cube.co.every((v) => v === 0)
    && cube.ep.every((v, i) => v === i) && cube.eo.every((v) => v === 0)) return [];
  const tw0 = twistOf(cube.co);
  const fl0 = flipOf(cube.eo);
  const sl0 = sliceOf(cube.ep);
  for (let i = 0; i < 8; i++) cpStack[i] = cube.cp[i];
  for (let i = 0; i < 12; i++) epStack[i] = cube.ep[i];
  for (const cap of [MAX_TOTAL, FALLBACK_TOTAL]) {
    best = null;
    bestLen = cap + 1;
    nodes1 = 0;
    nodes2 = 0;
    stopped = false;
    for (let d1 = 0; d1 <= MAX_DEPTH1 && d1 < bestLen && !stopped; d1++) {
      search1(0, d1, tw0, fl0, sl0, 6);
    }
    if (best !== null) return best;
  }
  return [];
}

// ------------------------------------------------------------------ driver

const IN_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

buildTables();
buildPruneTables();
for (const id of readdirSync(IN_DIR).sort()) {
  const facelets = readFileSync(join(IN_DIR, id, 'cube.txt'), 'utf8').trim();
  const cube = parseFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveCube(cube);
  mkdirSync(join(OUT_DIR, id), { recursive: true });
  writeFileSync(join(OUT_DIR, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}

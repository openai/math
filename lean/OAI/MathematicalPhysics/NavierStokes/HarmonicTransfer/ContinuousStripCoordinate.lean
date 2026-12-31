module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer
public import OAI.Analysis.AsymptoticField.Integer

/-!
# Strip indexing, seams, and the continuous coordinate

We index strips by `StripGridPoint`s: block, base cell height, and position within
the cell. A single continuous-through-the-layer coordinate corresponds to
the particle labels. It runs an interval of width `eta * qBand.len` per pin,
and maps to each local `q` coordinate by an affine map (either orientation).
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField

variable [Scale]

/-- One strip in the physical stack. -/
@[ext]
structure StripGridPoint where
  block : Block
  y : 𝓡
  strip : Strip
  grid : y / eta ∈ cInt
  nonneg : 0 ≤ y
  le : y + eta ≤ block.len

def Block.offset : Block → 𝓡
  | .inner => 0
  | .core => eta
  | .spin => eta + 1
  | .cap => eta + 2
  | .reserve => eta + 3
  | .outer => eta + 4

namespace StripGridPoint

def first : StripGridPoint where
  block := .inner
  y := 0
  strip := .lf
  grid := by simp
  nonneg := le_rfl
  le := by rw [zero_add]; exact le_rfl

def last : StripGridPoint where
  block := .outer
  y := 0
  strip := .rf
  grid := by simp
  nonneg := le_rfl
  le := by rw [zero_add]; exact le_rfl

instance : Inhabited StripGridPoint := ⟨first⟩

variable (p : StripGridPoint)

theorem y_mem : p.y ∈ yBand.dom :=
  yBand.ordConnected.out zero_mem_yBand p.block.len_mem
    ⟨p.nonneg, (le_add_of_nonneg_right (cpowN_pos _).le).trans p.le⟩

/-- Local q for a displacement `eta * e` around the leading edge. -/
def start (e : 𝓡) := p.strip.start + p.strip.sgn * e
/-- Local q for a displacement `eta * e` around the trailing edge. -/
def stop (e : 𝓡) := p.strip.stop + p.strip.sgn * e

@[simp] theorem start_zero : p.start 0 = p.strip.start := by simp [start]
@[simp] theorem stop_zero : p.stop 0 = p.strip.stop := by simp [stop]

/-- Consecutive strips. -/
inductive Adj (p p' : StripGridPoint) : Prop
  | strip (hb : p.block = p'.block) (hy : p.y = p'.y)
      (hs : p.strip.rank + 1 = p'.strip.rank)
  | cell (hb : p.block = p'.block) (hy : p.y + eta = p'.y)
      (hs : p.strip = .rf) (hs' : p'.strip = .lf)
  | block (hb : p.block.rank + 1 = p'.block.rank)
      (hy : p.y + eta = p.block.len) (hy' : p'.y = 0)
      (hs : p.strip = .rf) (hs' : p'.strip = .lf)

def rank := (p.block.offset + p.y) / eta * 9 + p.strip.rank
/-- Coordinate at the leading edge. -/
def offset := p.rank * (eta * qBand.len)

/-- Into the continuous-through-the-layer coordinate (label). -/
def coord (q : 𝓡) := p.offset + eta * p.strip.sgn * (q - p.strip.start)

/-- Into the local q coordinate. -/
def localQ (w : 𝓡) := p.start ((w - p.offset) / eta)

/-- `p` is a strip to read at `w`. Not unique at interfaces. -/
def Covers (w : 𝓡) : Prop :=
  (p = first ∨ p.offset ≤ w) ∧
    (p = last ∨ w ≤ p.offset + eta * qBand.len)

end StripGridPoint

/-- Single label band, with a margin for regularity at the edges. -/
def wide : Band where
  lo := 0
  hi := (eta + 2) * 18 * qBand.len
  margin := ‖eta‖ * qBand.margin
  radius := ‖eta‖ * qBand.radius
  lo_le := mul_nonneg
    (mul_nonneg (add_nonneg (cpowN_pos _).le (by norm_num)) (by norm_num))
    qBand.len_nonneg
  norm_lo := by simp
  norm_hi := by
    rw [norm_mul, norm_mul, norm_ofNat_col, mul_one]
    apply ProductBound.le_one _ (norm_nonneg _) qBand.norm_len
    exact (IsUltrametricDist.norm_add_le_max ..).trans
      (max_le norm_eta_le_one (norm_ofNat_col _).le)
  radius_pos := mul_pos (norm_pos_iff.mpr (cpowN_pos _).ne') qBand.radius_pos
  radius_le := mul_le_mul_of_nonneg_left qBand.radius_le (norm_nonneg _)
  margin_lt := (mul_le_of_le_one_left qBand.margin_pos.le norm_eta_le_one).trans_lt qBand.margin_lt

/-- Arbitrary choice of a covering strip. See `readPin_covers`, and
`readPin_eq` for reading consistently under a seam hypothesis. -/
def readPin (w : 𝓡) : StripGridPoint := Classical.epsilon fun p => p.Covers w

/-- Express a family in a single continuous-through-the-strips coordinate.
Use assuming agreement at seams. -/
def unroll {E : Type} (f : StripGridPoint → 𝓡 → E) (w : 𝓡) :=
  f (readPin w) ((readPin w).localQ w)

/-- Matching on seams with margin `δ`. -/
def Seams {E : Type} (f : StripGridPoint → 𝓡 → E) (δ : ℝ) : Prop :=
  ∀ ⦃p p' : StripGridPoint⦄, p.Adj p' → ∀ ⦃e : 𝓡⦄, ‖e‖ ≤ δ → f p (p.stop e) = f p' (p'.start e)

theorem StripGridPoint.edge_zero (p : StripGridPoint) (h : p.block.edge) : p.y = 0 :=
  le_antisymm (by simpa only [Block.len_eq_eta h, add_le_iff_nonpos_left] using p.le) p.nonneg

/-! ## Interfaces even on virtual cells

Sometimes we need to match seams not just at actual grid indices but
all over the smooth extension in the cell height y. We record here
exactly where to match. This is used e.g. in `FiberEquations.Join`.
-/

theorem Block.pre_end_mem (b : Block) : b.len - eta ∈ yBand.dom := by
  rw [sub_eq_add_neg]
  exact yBand.add_mem b.len_mem (by rw [norm_neg]; exact eta_margin)

namespace LayerCharging

@[ext]
structure Face where
  block : Block
  strip : Strip
  y : 𝓡
  stop : Bool

namespace Face

def first : Face := ⟨.inner, .lf, 0, false⟩
def last : Face := ⟨.outer, .rf, 0, true⟩

def q (p : Face) : 𝓡 := if p.stop then p.strip.stop else p.strip.start

def atQ (p : Face) (e : 𝓡) : 𝓡 := p.q + p.strip.sgn * e

end Face

/-- Virtual interfaces. On single-cell edge blocks, instead of going up
the η lattice, the leading face is to be held constant in y. -/
inductive Kiss : Face → Face → Prop
  | strip (b s s') (adj : s.rank + 1 = s'.rank) {y : 𝓡} (hy : y ∈ yBand.dom) :
      Kiss ⟨b, s, y, true⟩ ⟨b, s', y, false⟩
  | cell (b : Block) (many : b.edge = false) {y : 𝓡} (hy : y ∈ yBand.dom) :
      Kiss ⟨b, .rf, y, true⟩ ⟨b, .lf, y + eta, false⟩
  | edge (b : Block) (one : b.edge) {y : 𝓡} (hy : y ∈ yBand.dom) :
      Kiss ⟨b, .lf, y, false⟩ ⟨b, .lf, 0, false⟩
  | block (b b' : Block) (adj : b.rank + 1 = b'.rank) :
      Kiss ⟨b, .rf, b.len - eta, true⟩ ⟨b', .lf, 0, false⟩

variable {p p' : Face} {e : 𝓡}

@[simp] theorem Face.atQ_zero (p : Face) : p.atQ 0 = p.q := by simp [Face.atQ]

theorem Face.q_mem (p : Face) : p.q ∈ qBand.dom := by
  rw [Face.q]
  split
  · exact p.strip.stop_mem
  · exact p.strip.start_mem

theorem Face.atQ_mem (p : Face) (he : ‖e‖ ≤ qBand.margin) : p.atQ e ∈ qBand.dom :=
  qBand.add_mem p.q_mem (by unfold Strip.sgn; split <;> simpa using he)

theorem Kiss.y_left (h : Kiss p p') : p.y ∈ yBand.dom := by
  cases h with
  | strip _ _ _ _ hy | cell _ _ hy | edge _ _ hy => exact hy
  | block b => exact b.pre_end_mem

theorem Kiss.y_right (h : Kiss p p') : p'.y ∈ yBand.dom := by
  cases h with
  | strip _ _ _ _ hy => exact hy
  | cell _ _ hy => exact yBand.add_mem hy eta_margin
  | edge | block => exact zero_mem_yBand

end LayerCharging

namespace StripGridPoint

open LayerCharging

def face (p : StripGridPoint) (stop : Bool) : Face :=
  ⟨p.block, p.strip, p.y, stop⟩

theorem face_start (p : StripGridPoint) (e : 𝓡) : (p.face false).atQ e = p.start e := rfl

theorem face_stop (p : StripGridPoint) (e : 𝓡) : (p.face true).atQ e = p.stop e := rfl

theorem start_mem (p : StripGridPoint) {e} (he : ‖e‖ ≤ qBand.margin) : p.start e ∈ qBand.dom :=
  (p.face false).atQ_mem he

theorem stop_mem (p : StripGridPoint) {e} (he : ‖e‖ ≤ qBand.margin) : p.stop e ∈ qBand.dom :=
  (p.face true).atQ_mem he

/-- The virtual interfaces include all actual adjacencies. -/
theorem Adj.kiss {p p' : StripGridPoint} (h : p.Adj p') : Kiss (p.face true) (p'.face false) := by
  unfold face
  cases h with
  | strip hb hy hs =>
    rw [hb, hy]
    exact .strip _ _ _ hs p'.y_mem
  | cell hb hy hs hs' =>
    rw [hb, ← hy, hs, hs']
    refine .cell _ ?_ p.y_mem
    cases he : p'.block.edge
    · rfl
    exact ((add_pos_of_nonneg_of_pos p.nonneg (cpowN_pos _)).ne'
      (hy.trans (p'.edge_zero he))).elim
  | block hb hy hy' hs hs' =>
    rw [eq_sub_of_add_eq hy, hy', hs, hs']
    exact .block _ _ hb

end StripGridPoint

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PackPacket
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Brake
public import Mathlib.Tactic.DeriveFintype

/-!
# Short evolution intervals

We use two coupled cylinders. `full` goes all the way through emission.
`pre` stops before the emitting pulse; we use it for pre-emission focusing.
Solutions on the two segments must agree at `Early` times.
Both begin near `-2 * Dawn`, overlapping the long evolution.

* Segment times, slabs and their cover.
* How long we agree with the long solution (`Overlap`, at least through `-Dawn`);
  auxiliary intervals and clocks for working with the incoming data.
* Era-dependent resolution used further in `Frequency`.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set

variable [Scale]

open scoped FastNormed FastCol FastPack

/-! ## Spans

Time tiles for the cylinder. Same cap and collar as `timeTile`,
but flexible time interval.
-/

/-- Time interval, at least `T` long, for a slab. -/
structure Span where
  lo : 𝓡
  hi : 𝓡
  length : emissionTimescale ≤ hi - lo

namespace Span

variable (w : Span)

theorem le : w.lo ≤ w.hi := sub_nonneg.mp ((cpowN_pos _).le.trans w.length)

def tile : Tile 𝓡 :=
  Tile.onIcc w.lo w.hi Time.radius ‖K‖⁻¹ w.le Time.cap_pos Time.cap_le

abbrev slab := w.tile.prod zTile

theorem tile_cap : w.tile.cap = {v | ‖v‖ ≤ ‖K‖⁻¹} := rfl

theorem slab_mem {x : 𝓡 × 𝓡} : x ∈ w.slab.dom ↔ x.1 ∈ w.tile.dom :=
  ⟨And.left, fun h => ⟨h, trivial⟩⟩

open Time in
def last : Span :=
  ⟨start, stop, by
    rw [le_sub_iff_add_le]
    exact (add_le_of_nonpos_right start_neg.le).trans emissionTimescale_le_stop⟩

theorem last_slab : last.slab = HarmonicTransfer.slab := rfl

variable {t s : 𝓡} {R : ℝ}

theorem sub : Icc w.lo w.hi ⊆ w.tile.dom :=
  Tile.loosened.sub Time.radius_pos.le

theorem lo_mem : w.lo ∈ w.tile.dom := w.sub ⟨le_rfl, w.le⟩
theorem hi_mem : w.hi ∈ w.tile.dom := w.sub ⟨w.le, le_rfl⟩

theorem shift (ht : t ∈ w.tile.dom) (hs : ‖s - t‖ ≤ Time.radius) : s ∈ w.tile.dom :=
  Tile.loosened.shift ht hs

theorem left (ht : t ∈ w.tile.dom) (hle : t ≤ w.lo) : ‖t - w.lo‖ ≤ Time.radius :=
  Tile.loosened.left ht le_rfl hle

theorem right (ht : t ∈ w.tile.dom) (hle : w.hi ≤ t) : ‖t - w.hi‖ ≤ Time.radius :=
  Tile.loosened.right ht le_rfl hle

theorem ordConnected : w.tile.dom.OrdConnected :=
  Tile.loosened.ordConnected

theorem emissionTimescale_le : ‖emissionTimescale‖ ≤ ‖w.hi - w.lo‖ :=
  norm_mono (cpowN_pos _).le w.length

theorem norm_sub_lo (ht : t ∈ w.tile.dom) : ‖t - w.lo‖ ≤ ‖w.hi - w.lo‖ := by
  obtain ⟨x, hx, h⟩ := ht
  exact um_trans (h.trans (Time.radius_lt.le.trans w.emissionTimescale_le))
    (norm_mono (sub_nonneg.mpr hx.1) (sub_le_sub hx.2 le_rfl))

theorem norm_sub_le (ht : t ∈ w.tile.dom) (hs : s ∈ w.tile.dom) :
    ‖t - s‖ ≤ ‖w.hi - w.lo‖ :=
  um_trans (w.norm_sub_lo ht) (um_symm (w.norm_sub_lo hs))

theorem bound (ht : t ∈ w.tile.dom) (hl : ‖w.lo‖ ≤ R) (hu : ‖w.hi‖ ≤ R) : ‖t‖ ≤ R :=
  um_pass ((w.norm_sub_lo ht).trans (um_sub hu hl)) hl

theorem length_norm (hl : ‖w.lo‖ = R) (hu : ‖w.hi‖ < R) : ‖w.hi - w.lo‖ = R :=
  (um_sub_eq_right (hu.trans_eq hl.symm)).trans hl

end Span

/-!
## Pre-emission focusing times

`Dawn` is the long-to-short focusing switch scale in terminal units.
Use a somewhat longer window to construct the nominal background.
-/

/-- Switch scale between long and short evolutions in terminal units. -/
abbrev Dawn := ns 0.001

theorem norm_emissionTimescale_lt_Dawn : ‖emissionTimescale‖ < ‖Dawn‖ := by
  rw [norm_cpowN, norm_cpowN, Real.exp_lt_exp]
  norm_num [Ex.N, Ex.T]

namespace FocusingFixedPoint

def start := -(2 * Dawn)

def stop := -(emissionTimescale * clogN ^ 10)

theorem norm_stop : ‖stop‖ = ‖emissionTimescale‖ := by
  rw [stop, norm_neg, norm_mul, norm_pow, norm_clogN, one_pow, mul_one]

theorem start_lt_dawn : start < -Dawn :=
  neg_lt_neg (lt_mul_of_one_lt_left (cpowN_pos _) one_lt_two)

end FocusingFixedPoint

namespace ThroughLayer

theorem dawn_pos : 0 < Dawn := cpowN_pos _
theorem norm_dawn_pos : 0 < ‖Dawn‖ := norm_pos_iff.mpr dawn_pos.ne'

theorem norm_pre_start : ‖FocusingFixedPoint.start‖ = ‖Dawn‖ := by
  simp only [FocusingFixedPoint.start, norm_neg, norm_mul, norm_ofNat_col, one_mul]

variable {u t : 𝓡}

private theorem before_small (hu : u ≤ 0) (h : ‖u‖ = ‖Dawn‖) (ht : ‖t‖ ≤ ‖emissionTimescale‖) :
    u < t :=
  neg_lt_neg_iff.mp (col_lt (neg_nonneg.mpr hu) (by
    simpa [norm_neg, h] using ht.trans_lt norm_emissionTimescale_lt_Dawn))

private theorem before_time (hu : u ≤ 0) (h : ‖u‖ = ‖Dawn‖) (ht : t ∈ timeTile.dom) :
    u < t :=
  before_small hu h (Time.norm_le ht)

private theorem before (ht : ‖t‖ ≤ ‖emissionTimescale‖) : FocusingFixedPoint.start < t :=
  before_small (neg_nonpos.mpr (mul_nonneg (by norm_num) dawn_pos.le)) norm_pre_start ht

theorem pre_start_le_time_start : FocusingFixedPoint.start ≤ Time.start :=
  (before Time.norm_start.le).le

end ThroughLayer

def FocusingFixedPoint.win : Span where
  lo := FocusingFixedPoint.start
  hi := FocusingFixedPoint.stop
  length := by
    rw [le_sub_comm]
    exact (ThroughLayer.before (um_sub FocusingFixedPoint.norm_stop.le le_rfl)).le

namespace Nom

def start := -(4 * Dawn)

def win : Span where
  lo := start
  hi := Time.stop
  length := by
    rw [start, sub_neg_eq_add]
    exact le_add_of_le_of_nonneg Time.emissionTimescale_le_stop
      (mul_nonneg (by norm_num) ThroughLayer.dawn_pos.le)

end Nom

/-! ## Pre and full segments -/

namespace ThroughLayer

set_option backward.isDefEq.respectTransparency false in
/-- Cylinder run: pre-emission, or full. -/
inductive Segment
  | pre
  | full
  deriving DecidableEq, Fintype

variable {s : Segment} {t u : 𝓡}

namespace Segment

/-- Time span, from `-2 * Dawn` to `FocusingFixedPoint.stop` or `Time.stop`. -/
def win : Segment → Span
  | pre => FocusingFixedPoint.win
  | full =>
    { lo := FocusingFixedPoint.start
      hi := Time.stop
      length := Span.last.length.trans (sub_le_sub_left pre_start_le_time_start _) }

abbrev tile (s : Segment) := s.win.tile
abbrev slab (s : Segment) := s.win.slab

theorem lo (s : Segment) : s.win.lo = FocusingFixedPoint.start := by cases s <;> rfl

private theorem tiny_hi (s : Segment) : ‖s.win.hi‖ < ‖Dawn‖ := by
  cases s
  · exact FocusingFixedPoint.norm_stop.trans_lt norm_emissionTimescale_lt_Dawn
  · exact Time.norm_stop.trans_lt norm_emissionTimescale_lt_Dawn

private theorem lo_norm (s : Segment) : ‖s.win.lo‖ = ‖Dawn‖ := by rw [lo, norm_pre_start]

theorem length (s : Segment) : ‖s.win.hi - s.win.lo‖ = ‖Dawn‖ :=
  s.win.length_norm s.lo_norm s.tiny_hi

theorem norm_le (ht : t ∈ s.tile.dom) : ‖t‖ ≤ ‖Dawn‖ :=
  s.win.bound ht s.lo_norm.le s.tiny_hi.le

theorem last_sub_full : timeTile.dom ⊆ full.tile.dom :=
  fun _ ⟨x, hx, h⟩ => ⟨x, ⟨pre_start_le_time_start.trans hx.1, hx.2⟩, h⟩

theorem sub_full (s : Segment) : s.tile.dom ⊆ full.tile.dom := by
  cases s
  · have e : FocusingFixedPoint.stop ≤ Time.stop := (neg_nonpos.mpr
      (mul_nonneg (cpowN_pos _).le (pow_nonneg clogN_pos.le _))).trans Time.stop_pos.le
    exact fun _ ⟨x, hx, h⟩ => ⟨x, ⟨hx.1, hx.2.trans e⟩, h⟩
  · exact subset_rfl

private theorem early_stop (s : Segment) (h : Early t) : t ≤ s.win.hi := by
  cases s
  · exact (h.lt 10).le.trans (neg_le_neg (mul_comm emissionTimescale (clogN ^ 10)).le)
  · exact h.neg.le.trans Time.stop_pos.le

theorem mem_pre (ht : t ∈ s.tile.dom) (h : Early t) : t ∈ pre.tile.dom := by
  obtain ⟨x, hx, hu⟩ := s.sub_full ht
  exact ⟨x, ⟨hx.1, pre.early_stop
    (h.shift_small ((um_symm hu).trans_lt Time.radius_lt))⟩, hu⟩

theorem mem_last (ht : t ∈ s.tile.dom) (h : ¬ Early t) : t ∈ timeTile.dom := by
  obtain ⟨x, hx, hu⟩ := s.sub_full ht
  refine ⟨x, ⟨?_, hx.2⟩, hu⟩
  exact le_of_not_gt fun h' =>
    h ((early_start.mono h'.le).shift_small (hu.trans_lt Time.radius_lt))

theorem cover_slab {x} (hx : x ∈ full.slab.dom) :
    x ∈ pre.slab.dom ∧ Early x.1 ∨ x ∈ HarmonicTransfer.slab.dom ∧ ¬ Early x.1 := by
  by_cases h : Early x.1
  · exact .inl ⟨⟨mem_pre hx.1 h, hx.2⟩, h⟩
  · exact .inr ⟨⟨mem_last hx.1 h, hx.2⟩, h⟩

end Segment

/-! ## Seam times

Several nested intervals to overlap with the incoming long solution,
and brake clocks. `stopClock` stops at `frozen` (with `Keep` still true).
Later `quietBrake` is used for its cutoff (`fade`), exactly one throughout
`Keep`, dead by `-Dawn / 2`.
-/

/-- Exact agreement with the incoming solution. -/
def Overlap (t : 𝓡) := t < -(19 * Dawn / 20)

/-- May still use that solution's equations. -/
def Adjacent (t : 𝓡) := t < -(7 * Dawn / 10)

/-- Eventual value of the time freeze. -/
def frozen := -(3 * Dawn / 5)

/-- Use data from the incoming solution through these times. -/
def Keep (t : 𝓡) := t < -(56 * Dawn / 100)

def morningBrake (m n : ℕ) [m.AtLeastTwo] [n.AtLeastTwo] : Brake ‖Dawn‖ where
  atRest := -(ofNat(m) * Dawn / ofNat(n))
  neg := neg_neg_of_pos (div_pos (mul_pos Nat.ofNat_pos dawn_pos) Nat.ofNat_pos)
  size := by simp only [norm_neg, norm_div, norm_mul, norm_ofNat_col, one_mul, div_one]

/-- Stops at `frozen`. -/
def stopClock := morningBrake 3 5

def quietBrake := morningBrake 109 200

namespace Overlap

theorem of_le (h : t ≤ -Dawn) : Overlap t :=
  h.trans_lt (by linarith only [dawn_pos])

theorem mono (h : Overlap t) (hle : u ≤ t) : Overlap u := hle.trans_lt h

theorem openSet : IsOpen {t | Overlap t} := isOpen_Iio

open Filter Topology in
theorem eventually (h : Overlap t) : ∀ᶠ u in 𝓝 t, Overlap u := openSet.mem_nhds h

theorem adjacent (h : Overlap t) : Adjacent t :=
  lt_trans h (by linarith only [dawn_pos])

theorem start : Overlap FocusingFixedPoint.start := of_le FocusingFixedPoint.start_lt_dawn.le

theorem back (h : Overlap t) (hu : u ∈ uIcc FocusingFixedPoint.start t) : Overlap u :=
  (le_max_iff.mp hu.2).elim start.mono h.mono

end Overlap

/-- Past the initial pad used in retarded integrals (`fade` at one). -/
theorem Segment.pad_over (s : Segment) (h : ¬ Overlap t) :
    s.win.lo + (s.win.hi - s.win.lo) / 50 ≤ t := by
  apply le_trans _ (le_of_not_gt h)
  rw [s.lo, FocusingFixedPoint.start]
  linarith only [dawn_pos, col_lt dawn_pos.le s.tiny_hi]

namespace Adjacent

theorem lt (h : Adjacent t) : t < -(7 * Dawn / 10) := h

private theorem live (h : Adjacent t) : t < 1.005 * frozen :=
  h.lt.trans (by rw [frozen]; linarith only [dawn_pos])

theorem lt_frozen (h : Adjacent t) : t < frozen :=
  h.live.trans stopClock.react_lt

end Adjacent

namespace Keep

theorem openSet : IsOpen {t | Keep t} := isOpen_Iio

private theorem live (h : Keep t) : t < 1.005 * quietBrake.atRest :=
  lt_trans h (show _ < 1.005 * -(109 * Dawn / 200) by linarith only [dawn_pos])

theorem quiet (h : Keep t) : quietBrake.fade t = 1 := quietBrake.fade_one h.live.le

private theorem not_dead (h : Keep t) : t < quietBrake.atRest :=
  h.live.trans quietBrake.react_lt

theorem early (h : Keep t) : Early t :=
  early_start.mono (h.not_dead.trans
    (before_time quietBrake.neg.le quietBrake.size Time.start_mem)).le

theorem norm_eq (h : Keep t) {s : Segment} (ht : t ∈ s.tile.dom) : ‖t‖ = ‖Dawn‖ :=
  (s.norm_le ht).antisymm (quietBrake.size_le h.not_dead.le)

private theorem of_frozen (h : t ≤ frozen) : Keep t :=
  h.trans_lt (by rw [frozen]; linarith only [dawn_pos])

end Keep

theorem Adjacent.keep (h : Adjacent t) : Keep t := .of_frozen h.lt_frozen.le

theorem Adjacent.early (h : Adjacent t) : Early t := h.keep.early

theorem Overlap.early (h : Overlap t) : Early t := h.adjacent.early

/-! ## Time freeze -/

/-- Frozen time. Applies in lab coordinates. -/
def freeze := stopClock.clock

def freezeSpeed := dirDerivWithin univ 1 freeze

theorem Adjacent.freeze_eq (h : Adjacent t) : freeze t = t :=
  stopClock.live h.live.le

theorem freeze_le_frozen (t) : freeze t ≤ frozen := stopClock.le t

theorem freeze_keep (t) : Keep (freeze t) := .of_frozen (freeze_le_frozen t)

theorem early_freeze (t) : Early (freeze t) := (freeze_keep t).early

theorem Segment.freeze_mem (ht : t ∈ s.tile.dom) : freeze t ∈ s.tile.dom :=
  have h : Early frozen := (Keep.of_frozen le_rfl).early
  stopClock.mem s.win.ordConnected (s.win.sub
    ⟨s.lo.trans_le Overlap.start.adjacent.lt_frozen.le, s.early_stop h⟩) ht

theorem Segment.norm_freeze (ht : t ∈ s.tile.dom) : ‖freeze t‖ = ‖Dawn‖ :=
  stopClock.norm_clock (s.norm_le ht)

theorem regular_freeze : Regular freeze := stopClock.reg
theorem regular_freezeSpeed : Regular freezeSpeed := stopClock.regular_speed

theorem jet_freeze (ht : ‖t‖ ≤ ‖Dawn‖) :
    JetBound {v | ‖v‖ ≤ ‖Dawn‖} freeze t ‖Dawn‖ := stopClock.jet ht

theorem jet_freezeSpeed (ht : ‖t‖ ≤ ‖Dawn‖) :
    JetBound {v | ‖v‖ ≤ ‖Dawn‖} freezeSpeed t 1 := stopClock.jet_speed ht

theorem Adjacent.freezeSpeed_eq (h : Adjacent t) : freezeSpeed t = 1 :=
  stopClock.speed_one h.live

theorem last_freezeSpeed (h : t ∈ timeTile.dom) : freezeSpeed t = 0 :=
  stopClock.speed_zero (before_time stopClock.neg.le stopClock.size h)

/-! ## Resolution

The low-frequency feedback respects two axial resolutions:
a focusing one before emission and the wide wake resolution later.
On the pre segment, the scale of a time is still at least that of `T`.
-/

theorem pre_neg_bound (ht : t ∈ FocusingFixedPoint.win.tile.dom) :
    1000000 * emissionTimescale ≤ -t := by
  obtain ⟨x, hx, h⟩ := ht
  have hxt := col_lt (cpowN_pos _).le (h.trans_lt Time.radius_lt)
  have pow : (1000001 : 𝓡) ≤ clogN ^ 10 := by
    exact_mod_cast (natCast_lt_clogN 1000001).le.trans
      (le_self_pow₀ one_lt_clogN.le (by decide : (10 : ℕ) ≠ 0))
  have hi : x ≤ -(1000001 * emissionTimescale) := hx.2.trans (neg_le_neg
    ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left pow (cpowN_pos _).le)))
  linarith only [hi, hxt]

theorem norm_pre_ge (ht : t ∈ FocusingFixedPoint.win.tile.dom) : ‖emissionTimescale‖ ≤ ‖t‖ := by
  rw [← norm_neg t]
  exact norm_mono (cpowN_pos _).le
    ((le_mul_of_one_le_left (cpowN_pos _).le (by norm_num)).trans (pre_neg_bound ht))

namespace Segment
open Classical

/-- Times handled by the focusing construction. -/
def Focusing (s : Segment) (t : 𝓡) : Prop := s = .pre ∨ Early t

def tFreq (s : Segment) (t : 𝓡) : ℝ :=
  if s.Focusing t then ‖B‖ / ‖t‖ else ‖Om‖

def zFreq (s : Segment) (t z : 𝓡) : ℝ :=
  if s.Focusing t then ‖B‖ / max ‖t‖ (min ‖P‖ ‖z‖)
  else zRate .wide z

/-- Time/axial directions testing the desired resolution of low modes. -/
def directions (s : Segment) (x : 𝓡 × 𝓡) : Set (𝓡 × 𝓡) :=
  {v | ‖v.1‖ ≤ (s.tFreq x.1)⁻¹ ∧ ‖v.2‖ ≤ (s.zFreq x.1 x.2)⁻¹}

end Segment
end ThroughLayer
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

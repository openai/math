module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Data
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ContinuousStripCoordinate
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Slot
public import OAI.Analysis.AsymptoticField.Integer


open OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField Set

variable [Scale]

/-- Grid features for working at chosen speeds. -/
class ChargingGeometry.ReadySlot [Params] [ChargingGeometry.Selected] : Prop where
  top_eq : ChargingGeometry.grid.top = scalePowerNorm 1.00001
  center_v : ChargingGeometry.grid.Center (clog Slot.vStar)
  center_Pv : ChargingGeometry.grid.Center (clog (P * Slot.vStar))

/-- Prototype for charging, in slot units. -/
def lab [Params] [Layout] (b : Block) (i : Strip) (q : 𝓡) : 𝓡 :=
  (design b i q - U) * Slot.vStar

/-- Unit-scale masks in the speed layout, and support for angular data. -/
class Skyline where
  /-- Well in the bright bands. -/
  day : Block → Strip → 𝓡 → 𝓡
  /-- Envelope around `day`, still geo-safe. -/
  wideDay : Block → Strip → 𝓡 → 𝓡
  /-- Collar of very slow strands, at each shore. -/
  night : Block → Strip → 𝓡 → 𝓡
  /-- Slow spacing seed near each shore. -/
  gamma : Block → Strip → 𝓡 → 𝓡
  /-- String cutoff (before squaring). -/
  thread : Block → Strip → 𝓡 → 𝓡
  /-- Envelope also away from shores. -/
  hem : Block → Strip → 𝓡 → 𝓡
  /-- Where angular material is allowed. -/
  ang : Block → Strip → Set 𝓡
  /-- Mask around `ang` (within monotonically rising bright regions). -/
  gate : Block → Strip → 𝓡 → 𝓡
  /-- Just outside `ang`: to splice primitives from either side;
  one on the lower side, zero on the upper side. -/
  splice : Block → Strip → 𝓡 → 𝓡
  /-- Neighborhood width for `splice` and `gate`. -/
  reach : 𝓡
  /-- Bump cutoff supporting extra width for reserve programming in
  `(.reserve, .ld)`. -/
  booster : 𝓡 → 𝓡

open Skyline

def Corridor [Skyline] (b : Block) (i : Strip) (q : 𝓡) : Prop :=
  day b i q ≠ 1 ∧ night b i q ≠ 1

/-- Range for reserve programming. -/
structure ReserveWindow [Params] [ChargingGeometry.Selected] [Layout] (q : 𝓡) : Prop where
  low : Real.exp 0.08 ≤ ‖lab .reserve .ld q‖
  high : ‖lab .reserve .ld q‖ ≤ ‖Slot.t0‖⁻¹
  near : |cbar ChargingGeometry.grid.pitch
    (clog (lab .reserve .ld q) - ChargingGeometry.grid.origin)| ≤ 1

/-- Relative regularity of both sides of a cutoff. -/
structure SkyMask (f : 𝓡 → 𝓡) : Prop where
  reg : Regular f
  nonneg (q) : 0 ≤ f q
  le_one (q) : f q ≤ 1
  norm_le (q) : ‖f q‖ ≤ 1
  cjet (q) : JetBound {v | ‖v‖ ≤ 1} f q ‖f q‖
  cjet_sub (q) : JetBound {v | ‖v‖ ≤ 1} (fun q => 1 - f q) q ‖1 - f q‖
  norm_eq {q q'} (h : ‖q - q'‖ < 1) : ‖f q‖ = ‖f q'‖
  norm_eq_sub {q q'} (h : ‖q - q'‖ < 1) : ‖1 - f q‖ = ‖1 - f q'‖

/-- Positive spacing when positive, relative in valuation. -/
def RisingHere (f : 𝓡 → 𝓡) (q : 𝓡) : Prop :=
  0 ≤ deriv f q ∧ ‖deriv f q‖ = ‖f q‖

/-- This strip touches one of the free edges of the layer. -/
def shore (b : Block) (i : Strip) : Bool :=
  (b == .inner && i == .lf) || (b == .outer && i == .rf)

/-- Specific collar sizes at the two free edges. -/
class ShoreCut [Skyline] : Prop where
  dark {b i q} : shore b i → q ≤ 0.60 → night b i q = 1 ∧ gamma b i q = 0
  thread_zero {b i q} : shore b i → q ≤ 0.54 → thread b i q = 0
  thread_one {b i q} : 0.56 ≤ q → thread b i q = 1
  hem_one {b i q} : 0.52 ≤ q → hem b i q = 1
  off_thread {b i q} : ¬ shore b i → thread b i q = 1
  off_hem {b i q} : ¬ shore b i → hem b i q = 1

/-- The main specifications. "Wide day": speed well inside a band.
"Day": submask. "Gate": inside day, also with positive spacing.
`ang` is within a plateau of the gate. -/
class SkylineLaw [Params] [Layout] [ChargingGeometry.Selected] [Skyline] : Prop where
  lab_regular (b i) : Regular (lab b i)
  lab_nonneg (b i) {q} (hq : q ∈ qBand.dom) : 0 ≤ lab b i q
  lab_norm_le (b i) {q} (hq : q ∈ qBand.dom) : ‖lab b i q‖ ≤ ‖P * Slot.vStar‖
  lab_cjet (b i) {q} (hq : q ∈ qBand.dom) :
    JetBound {v | ‖v‖ ≤ 1} (lab b i) q ‖lab b i q‖
  lab_norm_eq (b i) {q q'} (hq : q ∈ qBand.dom) (hq' : q' ∈ qBand.dom)
    (h : ‖q - q'‖ < 1) : ‖lab b i q‖ = ‖lab b i q'‖
  day_mask (b i) : SkyMask (day b i)
  wideDay_mask (b i) : SkyMask (wideDay b i)
  night_mask (b i) : SkyMask (night b i)
  gamma_mask (b i) : SkyMask (gamma b i)
  thread_mask (b i) : SkyMask (thread b i)
  hem_mask (b i) : SkyMask (hem b i)
  gate_mask (b i) : SkyMask (gate b i)
  splice_mask (b i) : SkyMask (splice b i)
  booster_mask : SkyMask booster
  wideDay_safe {b i q} (hq : q ∈ qBand.dom) (h : wideDay b i q ≠ 0) :
    ChargingGeometry.grid.Safe (lab b i q)
  wideDay_fast {b i q} (hq : q ∈ qBand.dom) (h : wideDay b i q ≠ 0) :
    Real.exp 0.04 ≤ ‖lab b i q‖
  wideDay_near {b i q} (hq : q ∈ qBand.dom) (h : wideDay b i q ≠ 0) :
    |cbar ChargingGeometry.grid.pitch (clog (lab b i q) - ChargingGeometry.grid.origin)| ≤ 10000
  wideDay_night {b i q} (hq : q ∈ qBand.dom) (h : wideDay b i q ≠ 0) :
    night b i q = 0
  day_wide {b i q} (hq : q ∈ qBand.dom) (h : day b i q ≠ 0) :
    wideDay b i q = 1
  night_only {b i q} (hq : q ∈ qBand.dom) (h : night b i q ≠ 0) : shore b i
  night_lab {b i q} (hq : q ∈ qBand.dom) (h : night b i q ≠ 0) :
    lab b i q = 0
  gamma_speed {b i q} (hq : q ∈ qBand.dom) (h : gamma b i q ≠ 0) :
    ‖lab b i q‖ ≤ 1
  thread_night {b i q} (hq : q ∈ qBand.dom) (h : thread b i q ≠ 1) :
    night b i q = 1
  thread_gamma {b i q} (hq : q ∈ qBand.dom) (h : thread b i q ≠ 1) :
    gamma b i q = 0
  thread_hem {b i q} (hq : q ∈ qBand.dom) (h : thread b i q ≠ 0) :
    hem b i q = 1

  /- Corridors and strip boundaries -/
  corridor_rise {b i q} (hq : q ∈ qBand.dom) (h : Corridor b i q) :
    RisingHere (lab b i) q
  corridor_gamma {b i q} (hq : q ∈ qBand.dom) (h : Corridor b i q)
    (hs : ‖lab b i q‖ < 1) : deriv (gamma b i) q = 1
  shore_hem {b i q} (h : shore b i) (hq : q ∈ qBand.dom) (hl : ‖q - 1 / 2‖ < 1) :
    hem b i q = 0
  seam_day (b i) {q} (hq : q ∈ qBand.dom)
    (he : ‖q - 1 / 2‖ < 1 ∧ shore b i = false ∨ ‖q - 4‖ < 1) :
    day b i q = 1

  /- Angular material -/
  ang_closed (b i) : IsClosed (ang b i)
  gate_of_ang {b i q} (h : q ∈ ang b i) : gate b i q = 1
  gate_mem {b i q} (h : gate b i q ≠ 0) : q ∈ Icc 0.9 3.2
  gate_day {b i q} (h : gate b i q ≠ 0) : day b i q = 1
  gate_rise {b i q} (h : gate b i q ≠ 0) : RisingHere (lab b i) q
  reach_pos : 0 < reach
  reach_norm : ‖reach‖ = 1
  reach_gate {b i q w} (h : w ∈ ang b i) (hq : |q - w| ≤ 2 * reach) : gate b i q = 1
  reach_lab {b i q w} (h : w ∈ ang b i) (hq : |q - w| ≤ 2 * reach) :
    ‖lab b i q‖ = ‖lab b i w‖
  splice_eq {b i q w} (h : w ∈ ang b i) (hn : q ∉ ang b i)
    (hq : |q - w| ≤ 2 * reach) :
    splice b i q = if q < w then 1 else 0
  ang_plain {b i} (h : channel b i = .plain) : ang b i = ∅
  ang_strip {b i} (h : channel b i = .main ∨ channel b i = .fast) :
    ang b i = Icc 0.94 3.11

  /- Ordinary speed strips for programming -/
  lab_main {b i q} (h : channel b i = .main) (hq : q ∈ qBand.dom) :
    ‖lab b i q‖ = ‖Slot.vStar‖
  lab_fast {b i q} (h : channel b i = .fast) (hq : q ∈ qBand.dom) :
    ‖lab b i q‖ = ‖P * Slot.vStar‖

  /- Reserve speed sweep and programming window -/
  reserve_gate_bound {q} (h : gate .reserve .ld q ≠ 0) :
    ‖lab .reserve .ld q‖ * ‖Slot.t0‖ ≤ Real.exp 0.0001
  reserve_pos (q) : 0 < lab .reserve .ld q
  reserve_start {q} (hq : q ≤ 1) : ‖lab .reserve .ld q‖ < Real.exp 0.08
  reserve_end {q} (hq : 3 ≤ q) : ‖Slot.t0‖⁻¹ < ‖lab .reserve .ld q‖
  booster_ang {q} (h : booster q ≠ 0) : q ∈ ang .reserve .ld
  booster_window {q} (h : ReserveWindow q) : booster q = 1

/-- If such a mask is zero, it is zero on the open unit ball. -/
theorem SkyMask.zero_iff {f} (hf : SkyMask f) {q q'} (h : ‖q - q'‖ < 1) :
    f q = 0 ↔ f q' = 0 := by
  rw [← norm_eq_zero, hf.norm_eq h, norm_eq_zero]

theorem SkyMask.one_iff {f} (hf : SkyMask f) {q q'} (h : ‖q - q'‖ < 1) :
    f q = 1 ↔ f q' = 1 := by
  rw [eq_comm, ← sub_eq_zero, ← norm_eq_zero, hf.norm_eq_sub h,
    norm_eq_zero, sub_eq_zero, eq_comm]

theorem RisingHere.pos {f} {q} (h : RisingHere f q) (hp : 0 < f q) : 0 < deriv f q :=
  h.1.lt_of_ne' (by rw [← norm_ne_zero_iff, h.2]; exact norm_ne_zero_iff.mpr hp.ne')

theorem qBand.gate : Icc 0.9 3.2 ⊆ qBand.dom :=
  fun _ hx => qBand.Icc_dom (Icc_subset_Icc
    (show (1 / 2 : 𝓡) ≤ 0.9 by norm_num)
    (show (3.2 : 𝓡) ≤ 4 by norm_num) hx)

namespace SkylineLaw

variable [Params] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]
  {b : Block} {i : Strip} {q : 𝓡}

theorem day_night (hq : q ∈ qBand.dom) (h : day b i q ≠ 0) :
    night b i q = 0 :=
  wideDay_night hq (by rw [day_wide hq h]; exact one_ne_zero)

theorem day_safe (hq : q ∈ qBand.dom) (h : day b i q ≠ 0) :
    ChargingGeometry.grid.Safe (lab b i q) :=
  wideDay_safe hq (by rw [day_wide hq h]; exact one_ne_zero)

theorem day_gamma (hq : q ∈ qBand.dom) (h : day b i q ≠ 0) :
    gamma b i q = 0 :=
  not_ne_iff.mp (fun hn => (day_safe hq h).norm_lower.not_ge (gamma_speed hq hn))

theorem day_thread (hq : q ∈ qBand.dom) (h : day b i q ≠ 0) :
    thread b i q = 1 := by
  by_contra h'
  exact zero_ne_one ((day_night hq h).symm.trans (thread_night hq h'))

theorem corridor_thread (hq : q ∈ qBand.dom) (h : Corridor b i q) :
    thread b i q = 1 := by
  by_contra h'
  exact h.2 (thread_night hq h')

theorem shore_thread (h : shore b i) (hq : q ∈ qBand.dom) (hl : ‖q - 1 / 2‖ < 1) :
    thread b i q = 0 := by
  by_contra h'
  exact zero_ne_one ((shore_hem h hq hl).symm.trans (thread_hem hq h'))

theorem shore_night (h : shore b i) (hq : q ∈ qBand.dom) (hl : ‖q - 1 / 2‖ < 1) :
    night b i q = 1 :=
  thread_night hq (by rw [shore_thread h hq hl]; exact zero_ne_one)

theorem gate_dom (h : gate b i q ≠ 0) : q ∈ qBand.dom :=
  qBand.gate (gate_mem h)

theorem gate_safe (h : gate b i q ≠ 0) : ChargingGeometry.grid.Safe (lab b i q) :=
  day_safe (gate_dom h) (by rw [gate_day h]; exact one_ne_zero)

theorem gate_edge (b i) (hq : ‖q - 1 / 2‖ < 1 ∨ ‖q - 4‖ < 1) :
    gate b i q = 0 := by
  rcases hq with h | h
  · rw [(gate_mask b i).zero_iff h]
    by_contra h'
    exact not_le.mpr (by norm_num : (1 / 2 : 𝓡) < 0.9) (gate_mem h').1
  · rw [(gate_mask b i).zero_iff h]
    by_contra h'
    exact not_le.mpr (by norm_num : (3.2 : 𝓡) < 4) (gate_mem h').2

theorem not_ang_edge (b i) (hq : ‖q - 1 / 2‖ < 1 ∨ ‖q - 4‖ < 1) :
    q ∉ ang b i :=
  fun h => zero_ne_one ((gate_edge b i hq).symm.trans (gate_of_ang h))

end SkylineLaw

theorem ReserveWindow.mem [Params] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]
    {q} (h : ReserveWindow q) : q ∈ Icc 1 3 :=
  ⟨le_of_not_gt fun hq => (SkylineLaw.reserve_start hq.le).not_ge h.low,
    le_of_not_gt fun hq => (SkylineLaw.reserve_end hq.le).not_ge h.high⟩

/-!
## Seam lemmas for the speed layout

At paired faces in the sense of `LayerCharging.Kiss`, speed germs match, and
there is a simple dichotomy for mask values. At the free banks of the
layer it is night; everywhere else the seams are in daylight (hence
geo-safe). We match at all offsets in the collars.
-/

namespace LayerCharging

open SkylineLaw

/-- This face is at one of the two free banks of the layer. -/
def Face.free (p : Face) : Bool :=
  shore p.block p.strip && (p.stop == p.strip.down)

@[simp] theorem Face.first_free : first.free = true := rfl

@[simp] theorem Face.last_free : last.free = true := rfl

namespace Face

variable (p : Face) {e : 𝓡}

theorem free_iff : p.free ↔ shore p.block p.strip ∧ p.stop = p.strip.down := by
  simp [free]

theorem rim (he : ‖e‖ ≤ qBand.margin) :
    ‖p.atQ e - (if p.stop = p.strip.down then 1 / 2 else 4)‖ < 1 := by
  have h : (if p.stop = p.strip.down then 1 / 2 else 4) = p.q := by
    rw [Face.q, Strip.start, Strip.stop]
    cases p.stop <;> cases p.strip.down <;> rfl
  rw [h, atQ, add_sub_cancel_left, Strip.sgn]
  split <;> simpa using he.trans_lt qBand.margin_lt

theorem atQ_edge (he : ‖e‖ ≤ qBand.margin) :
    ‖p.atQ e - 1 / 2‖ < 1 ∨ ‖p.atQ e - 4‖ < 1 := by
  have r := p.rim he
  split at r
  · left; exact r
  · right; exact r

variable [Params] [Layout] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]

theorem gate_eq (he : ‖e‖ ≤ qBand.margin) : gate p.block p.strip (p.atQ e) = 0 :=
  gate_edge _ _ (p.atQ_edge he)

theorem not_ang (he : ‖e‖ ≤ qBand.margin) : p.atQ e ∉ ang p.block p.strip :=
  not_ang_edge _ _ (p.atQ_edge he)

/-- Mask values at a strip boundary. -/
structure Apron (p : Face) (e d n : 𝓡) : Prop where
  day_val : day p.block p.strip (p.atQ e) = d
  wideDay_val : wideDay p.block p.strip (p.atQ e) = d
  thread_val : thread p.block p.strip (p.atQ e) = d
  hem_val : hem p.block p.strip (p.atQ e) = d
  night_val : night p.block p.strip (p.atQ e) = n
  gamma_val : gamma p.block p.strip (p.atQ e) = 0

theorem apron (he : ‖e‖ ≤ qBand.margin) :
    p.Apron e (if p.free then 0 else 1) (if p.free then 1 else 0) := by
  have m := p.atQ_mem he
  have r := p.rim he
  split
  next h =>
    obtain ⟨sh, st⟩ := (free_iff p).mp h
    rw [ite_eq_left st] at r
    have n := shore_night sh m r
    have t := shore_thread sh m r
    have z := n.trans_ne one_ne_zero
    exact ⟨not_ne_iff.mp fun hn => z (day_night m hn),
      not_ne_iff.mp fun hn => z (wideDay_night m hn),
      t, shore_hem sh m r, n, thread_gamma m (t.trans_ne zero_ne_one)⟩
  next h =>
    have d := seam_day p.block p.strip m (by
      split at r
      next st =>
        exact Or.inl ⟨r, Bool.eq_false_iff.mpr fun sh => h ((free_iff p).mpr ⟨sh, st⟩)⟩
      next => exact Or.inr r)
    have z := d.trans_ne one_ne_zero
    have t := day_thread m z
    exact ⟨d, day_wide m z, t, thread_hem m (t.trans_ne one_ne_zero), day_night m z, day_gamma m z⟩

theorem hem_eq (he : ‖e‖ ≤ qBand.margin) :
    hem p.block p.strip (p.atQ e) = if p.free then 0 else 1 :=
  (p.apron he).hem_val

theorem thread_eq (he : ‖e‖ ≤ qBand.margin) :
    thread p.block p.strip (p.atQ e) = if p.free then 0 else 1 :=
  (p.apron he).thread_val

theorem night_eq (he : ‖e‖ ≤ qBand.margin) :
    night p.block p.strip (p.atQ e) = if p.free then 1 else 0 :=
  (p.apron he).night_val

theorem gamma_eq (he : ‖e‖ ≤ qBand.margin) : gamma p.block p.strip (p.atQ e) = 0 :=
  (p.apron he).gamma_val

theorem not_corridor (he : ‖e‖ ≤ qBand.margin) :
    ¬ Corridor p.block p.strip (p.atQ e) := by
  rw [Corridor, (p.apron he).day_val, p.night_eq he]
  split <;> simp

end Face

namespace Kiss

variable {p p' : Face} {e : 𝓡}

section

omit [Scale]

private theorem strip_free {s s' : Strip} (h : s.rank + 1 = s'.rank) (b : Block) :
    (shore b s && (true == s.down)) = (shore b s' && (false == s'.down)) := by
  cases s <;> cases s' <;> cases h <;> cases b <;> rfl

private theorem block_ne {b b' : Block} (h : b.rank + 1 = b'.rank) :
    b ≠ .outer ∧ b' ≠ .inner := by
  cases b <;> cases b' <;> cases h <;> decide

private theorem cell_ne {b : Block} (h : b.edge = false) :
    b ≠ .outer ∧ b ≠ .inner := by
  cases b <;> cases h <;> decide

end

theorem free_eq (h : Kiss p p') : p.free = p'.free := by
  cases h with
  | strip b _ _ adj => exact strip_free adj b
  | cell b many => cases b <;> cases many <;> rfl
  | edge => rfl
  | block b b' adj => cases b <;> cases b' <;> cases adj <;> rfl

variable [Layout]
section Seam
variable [LayoutBounds]

private theorem cell_design {b b' : Block} (h : b ≠ .outer ∧ b' ≠ .inner)
    (he : ‖e‖ < 1) :
    design b .rf (1 / 2 + -1 * e) = design b' .lf (1 / 2 + 1 * e) := by
  rw [LayoutBounds.stop b he, LayoutBounds.start b' he,
    ite_eq_right h.1, ite_eq_right h.2]

theorem design_eq (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    design p.block p.strip (p.atQ e) = design p'.block p'.strip (p'.atQ e) := by
  have he' : ‖e‖ < 1 := he.trans_lt qBand.margin_lt
  cases h with
  | strip b _ _ adj => exact LayoutBounds.seam b adj he'
  | cell _ many => exact cell_design (cell_ne many) he'
  | edge => rfl
  | block _ _ adj => exact cell_design (block_ne adj) he'

theorem lab_eq [Params] (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    lab p.block p.strip (p.atQ e) = lab p'.block p'.strip (p'.atQ e) := by
  rw [lab, lab, h.design_eq he]

end Seam

variable [Params] [ChargingGeometry.Selected] [Skyline] [SkylineLaw]

theorem day_eq (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    day p.block p.strip (p.atQ e) = day p'.block p'.strip (p'.atQ e) := by
  rw [(p.apron he).day_val, (p'.apron he).day_val, h.free_eq]

theorem wideDay_eq (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    wideDay p.block p.strip (p.atQ e) = wideDay p'.block p'.strip (p'.atQ e) := by
  rw [(p.apron he).wideDay_val, (p'.apron he).wideDay_val, h.free_eq]

theorem night_eq (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    night p.block p.strip (p.atQ e) = night p'.block p'.strip (p'.atQ e) := by
  rw [p.night_eq he, p'.night_eq he, h.free_eq]

theorem thread_eq (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    thread p.block p.strip (p.atQ e) = thread p'.block p'.strip (p'.atQ e) := by
  rw [p.thread_eq he, p'.thread_eq he, h.free_eq]

theorem hem_eq (h : Kiss p p') (he : ‖e‖ ≤ qBand.margin) :
    hem p.block p.strip (p.atQ e) = hem p'.block p'.strip (p'.atQ e) := by
  rw [p.hem_eq he, p'.hem_eq he, h.free_eq]

end Kiss
end LayerCharging
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes

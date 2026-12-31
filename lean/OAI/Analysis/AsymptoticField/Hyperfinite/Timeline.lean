module

public import OAI.Analysis.AsymptoticField.Hyperfinite.TimelineDefs
public import OAI.Analysis.AsymptoticField.Hyperfinite.Hyper
public import OAI.Analysis.AsymptoticField.Magnitude
public import OAI.Analysis.AsymptoticField.Hyperfinite.Basic
public import OAI.Analysis.AsymptoticField.Thicken
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums

/-!
# Timelines

Gluing along a hyperfinite list of strictly increasing breakpoints.

* Locating a time on the timeline: exact covering. As well as the
  literal `seg`ments, we consider `row`s (first and last extending to infinity).
* If consecutive formulas agree at the seams, can glue. If they
  agree through fixed collars that fit under all durations, can glue
  on those collars too (`Fits`).
* These gluings preserve near-internality with parameters. The
  index needn't be near-internal, but is unambiguous up to seams
  and representable up to that ambiguity.
* Normalized coordinates on segments.
* Checking derivatives segmentwise.
* Telescoping estimates.
* Uniform subdivision with prescribed step size (in norm).

See `Hyperfinite.TimelineDefs` for the data definitions.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.Analysis.AsymptoticField

@[expose] public noncomputable section

namespace Hyperfinite

open Set Hyper

variable [Scale]

namespace Timeline

/-! ## Locating -/

section

variable (T : Timeline) {i j : Hyper ℕ} {x : 𝓡} {r : ℝ}

-- Go to an internal lift: consecutive inequalities are strict there,
-- so we can transfer monotonicity, then descend non-strict inequalities.
theorem mono (h : i ≤ j) (hj : j ≤ T.n) : T.t i ≤ T.t j := by
  obtain ⟨t, ht⟩ := NearlyInternalOn.representing T.ni
  have step : ∀ a < T.n, t a ≤ t (a + 1) :=
    fun a ha => ((ht a ha.le).lt (ht _ (hsucc_le ha)) (T.step a ha)).le
  refine (ht _ (h.trans hj)).le (ht _ hj) ?_
  transfer k [h, hj, step]
  exact monotoneOn_of_le_succ ordConnected_Iic (fun a _ _ ha => step a ha) (h.trans hj) hj h

theorem strict (h : i < j) (hj : j ≤ T.n) : T.t i < T.t j :=
  (T.step _ (h.trans_le hj)).trans_le (T.mono (hsucc_le h) hj)

theorem start_lt_stop : T.start < T.stop := T.strict T.pos le_rfl

theorem seg_subset (hi : i < T.n) : T.seg i ⊆ T.span :=
  Icc_subset_Icc (T.mono (zero_le_nat _) hi.le) (T.mono (hsucc_le hi) le_rfl)

theorem left_mem (hi : i < T.n) : T.t i ∈ T.seg i := left_mem_Icc.mpr (T.step _ hi).le
theorem right_mem (hi : i < T.n) : T.t (i + 1) ∈ T.seg i := right_mem_Icc.mpr (T.step _ hi).le

theorem start_mem : T.start ∈ T.span := left_mem_Icc.mpr T.start_lt_stop.le
theorem stop_mem : T.stop ∈ T.span := right_mem_Icc.mpr T.start_lt_stop.le

theorem seg_row : T.seg i ⊆ T.row i := fun _ h => ⟨fun _ => h.1, fun _ => h.2⟩

theorem mem_seg_of_row (hi : i < T.n) (hx : x ∈ T.span) (hr : x ∈ T.row i) :
    x ∈ T.seg i := by
  constructor
  · rcases (zero_le_nat i).eq_or_lt with rfl | h
    · exact hx.1
    · exact hr.1 h
  · rcases (hsucc_le hi).eq_or_lt with h | h
    · rw [h]; exact hx.2
    · exact hr.2 h

theorem dur_pos (hi : i < T.n) : 0 < T.dur i := sub_pos.mpr (T.step _ hi)

/-- Index of the last segment. -/
def last := T.n - 1

theorem last_add : T.last + 1 = T.n := by
  unfold last
  have h := T.pos
  transfer k [h]
  exact Nat.sub_add_cancel h

theorem last_lt : T.last < T.n := hsucc_le_iff.mp T.last_add.le

theorem row_left_of_le (hx : x ≤ T.start) : x ∈ T.row 0 :=
  ⟨fun h => False.elim ((lt_irrefl _) h), fun _ => hx.trans (T.step _ T.pos).le⟩

theorem row_right_of_ge (hx : T.stop ≤ x) : x ∈ T.row T.last :=
  ⟨fun _ => (T.mono T.last_lt.le le_rfl).trans hx,
    fun h => False.elim (h.not_ge T.last_add.ge)⟩

omit [Scale] in
private theorem select (n : ℕ) (hn : 0 < n) (t : ℕ → ℝ) (x : ℝ) :
    ∃ i < n, (0 < i → t i ≤ x) ∧ (i + 1 < n → x ≤ t (i + 1)) := by
  classical
  let p i := i < n ∧ (0 < i → t i ≤ x)
  have h : p 0 := ⟨hn, by simp⟩
  obtain ⟨hi, hl⟩ := Nat.findGreatest_spec (Nat.zero_le n) h
  refine ⟨_, hi, hl, fun h => le_of_not_gt fun g => ?_⟩
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := p) h.le ⟨h, fun _ => g.le⟩)

/-- An internal row selector (acting on representatives; not necessarily single-valued
on `𝓡`). -/
theorem exists_selector : ∃ f : ℕ → ℝ → ℕ, ∀ (x : RepresentativeSequence ℝ) (a : 𝓡), Represents x a →
    let i := Hyper.mk (fun k => f k (x k))
    i < T.n ∧ a ∈ T.row i := by
  obtain ⟨t, ht⟩ := NearlyInternalOn.representing T.ni
  obtain ⟨f, hf⟩ : ∃ f : Hyper (ℝ → ℕ), ∀ x,
      f x < T.n ∧ (0 < f x → t (f x) ≤ x) ∧ (f x + 1 < T.n → x ≤ t (f x + 1)) := by
    have h := T.pos
    transfer k [h]
    exact Classical.axiomOfChoice (select _ h _)
  refine ⟨f.seq, fun x a hx => ?_⟩
  change (Hyper.mk f.seq) (Hyper.mk x) < T.n ∧ a ∈ T.row ((Hyper.mk f.seq) (Hyper.mk x))
  rw [f.mk_seq]
  have h := projectsTo_mk.mpr hx
  obtain ⟨hi, hl, hr⟩ := hf (Hyper.mk x)
  exact ⟨hi, fun g => (ht _ hi.le).le h (hl g), fun g => h.le (ht _ g.le) (hr g)⟩

private theorem idx_spec (x : 𝓡) : T.idx x < T.n ∧ x ∈ T.row (T.idx x) := by
  apply Classical.epsilon_spec (p := fun i => i < T.n ∧ x ∈ T.row i)
  obtain ⟨_, h⟩ := T.exists_selector
  exact ⟨_, h _ _ (represents_reprSeq x)⟩

theorem idx_lt (x : 𝓡) : T.idx x < T.n := (T.idx_spec x).1

theorem row_idx (x : 𝓡) : x ∈ T.row (T.idx x) := (T.idx_spec x).2

theorem seg_idx (h : x ∈ T.span) : x ∈ T.seg (T.idx x) :=
  T.mem_seg_of_row (T.idx_lt x) h (T.row_idx x)

/-- Rows meet only at neighbors' boundaries. -/
theorem seam (h : i < j) (hj : j < T.n) (hi' : x ∈ T.row i) (hj' : x ∈ T.row j) :
    j = i + 1 ∧ x = T.t j := by
  have l := hj'.1 ((zero_le_nat _).trans_lt h)
  have r := hi'.2 ((hsucc_le h).trans_lt hj)
  rcases (hsucc_le h).eq_or_lt with e | g
  · rw [e] at r
    exact ⟨e.symm, le_antisymm r l⟩
  exact False.elim ((T.strict g hj.le).not_ge (l.trans r))

-- Also used for the collared version below.
private theorem idx_eq_of_pair {Y : Sort*} (f : Hyper ℕ → Y) (P : Hyper ℕ → Prop)
    (pair : ∀ j k, j < k → k < T.n → P j → P k → f j = f k)
    (hp : P (T.idx x)) (hi : i < T.n) (hq : P i) : f (T.idx x) = f i := by
  rcases lt_trichotomy (T.idx x) i with h | h | h
  · exact pair _ _ h hi hp hq
  · rw [h]
  · exact (pair _ _ h (T.idx_lt x) hq hp).symm

/-- Shared values at the seams suffice to glue on whole rows. -/
theorem idx_eq {Y : Sort*} (f : Hyper ℕ → Y)
    (match_ : ∀ j, j + 1 < T.n → x = T.t (j + 1) → f j = f (j + 1))
    (hi : i < T.n) (hi' : x ∈ T.row i) : f (T.idx x) = f i := by
  refine T.idx_eq_of_pair f (fun k => x ∈ T.row k) ?_ (T.row_idx x) hi hi'
  intro j k h hk hj' hk'
  obtain ⟨rfl, hx⟩ := T.seam h hk hj' hk'
  exact match_ _ hk hx

theorem glue_eq_row {Y : Type*} {f : Hyper ℕ → 𝓡 → Y}
    (match_ : ∀ j, j + 1 < T.n → f j (T.t (j + 1)) = f (j + 1) (T.t (j + 1)))
    (hi : i < T.n) (hi' : x ∈ T.row i) :
    T.glue f x = f i x := by
  refine T.idx_eq (fun k => f k x) ?_ hi hi'
  rintro j hj rfl
  exact match_ j hj

theorem glue_eq {Y : Type*} {f : Hyper ℕ → 𝓡 → Y}
    (match_ : ∀ j, j + 1 < T.n → f j (T.t (j + 1)) = f (j + 1) (T.t (j + 1)))
    (hi : i < T.n) (hi' : x ∈ T.seg i) :
    T.glue f x = f i x :=
  T.glue_eq_row match_ hi (T.seg_row hi')

/-! ## Gluing with collars -/

theorem thicken_seg_subset (hi : i < T.n) : thicken r (T.seg i) ⊆ thicken r T.span :=
  thicken_set_mono (T.seg_subset hi)

theorem mem_thicken_of_row (hi : i < T.n) (hx : x ∈ thicken r T.span) (hr : x ∈ T.row i) :
    x ∈ thicken r (T.seg i) := by
  have pos := thicken_pos hx
  obtain ⟨l, r⟩ := (mem_thicken_Icc pos T.start_lt_stop.le).mp hx
  refine (mem_thicken_Icc pos (T.step i hi).le).mpr ⟨?_, ?_⟩
  · rcases (Hyper.zero_le_nat i).eq_or_lt with rfl | h
    · exact l
    · exact .le (hr.1 h)
  · rcases (Hyper.hsucc_le hi).eq_or_lt with e | h
    · rw [e]
      exact r
    · exact .le (hr.2 h)

theorem thicken_idx (hx : x ∈ thicken r T.span) : x ∈ thicken r (T.seg (T.idx x)) :=
  T.mem_thicken_of_row (T.idx_lt x) hx (T.row_idx x)

namespace Fits

variable {T} (fit : T.Fits r)
include fit

theorem seam_row (h : i < j) (hj : j < T.n)
    (hx : x ∈ thicken r (T.row i)) (hx' : x ∈ thicken r (T.row j)) :
    j = i + 1 ∧ ‖x - T.t j‖ < r := by
  have hj' : 0 < j := (zero_le_nat i).trans_lt h
  have hi : i + 1 < T.n := (hsucc_le h).trans_lt hj
  obtain ⟨a, ha, d⟩ := hx
  obtain ⟨b, hb, d'⟩ := hx'
  have upper := (Fringe.ball d).trans_le (ha.2 hi)
  have lower := (Fringe.ball' d').of_le (hb.1 hj')
  rcases (hsucc_le h).eq_or_lt with e | g
  · refine ⟨e.symm, ?_⟩
    rw [e] at upper
    exact upper.close lower fit.pos
  · have low := lower.of_le (T.mono (hsucc_le g) hj.le)
    have step := T.step _ hi
    exact False.elim (lt_irrefl _ ((low.trans upper).lower step (fit.le _ hi)))

/-- Suppose formulas match on the collar of each seam. Where x is within
the collar of a row, that row's formula can be used in place of the one
selected by `idx`. -/
theorem idx_eq_row {Y : Sort*} (f : Hyper ℕ → Y)
    (match_ : ∀ j, j + 1 < T.n → ‖x - T.t (j + 1)‖ < r → f j = f (j + 1))
    (hi : i < T.n) (hx : x ∈ thicken r (T.row i)) : f (T.idx x) = f i := by
  refine T.idx_eq_of_pair f (fun k => x ∈ thicken r (T.row k)) ?_
    (subset_thicken fit.pos (T.row_idx x)) hi hx
  intro j k h hk hj' hk'
  obtain ⟨rfl, hx⟩ := fit.seam_row h hk hj' hk'
  exact match_ _ hk hx

theorem glue_eq_row {Y : Type*} {f : Hyper ℕ → 𝓡 → Y}
    (match_ : ∀ j, j + 1 < T.n → ∀ x, ‖x - T.t (j + 1)‖ < r → f j x = f (j + 1) x)
    (hi : i < T.n) (hx : x ∈ thicken r (T.row i)) :
    T.glue f x = f i x :=
  fit.idx_eq_row (fun j => f j x) (fun j hj => match_ j hj x) hi hx

theorem glue_ball {Y : Type*} {f : Hyper ℕ → 𝓡 → Y}
    (match_ : ∀ j, j + 1 < T.n → ∀ x, ‖x - T.t (j + 1)‖ < r → f j x = f (j + 1) x)
    (hi : i < T.n) (hx : x ∈ T.row i) :
    EqOn (T.glue f) (f i) (Metric.ball x r) :=
  fun _ hy => fit.glue_eq_row match_ hi ⟨x, hx, mem_ball_iff_norm.mp hy⟩

theorem seam (h : i < j) (hj : j < T.n)
    (hx : x ∈ thicken r (T.seg i)) (hx' : x ∈ thicken r (T.seg j)) :
    j = i + 1 ∧ ‖x - T.t j‖ < r :=
  fit.seam_row h hj (thicken_set_mono T.seg_row hx) (thicken_set_mono T.seg_row hx')

theorem idx_eq {Y : Sort*} (f : Hyper ℕ → Y)
    (match_ : ∀ j, j + 1 < T.n → ‖x - T.t (j + 1)‖ < r → f j = f (j + 1))
    (hi : i < T.n) (hx : x ∈ thicken r (T.seg i)) : f (T.idx x) = f i :=
  fit.idx_eq_row f match_ hi (thicken_set_mono T.seg_row hx)

theorem glue_eq {Y : Type*} {f : Hyper ℕ → 𝓡 → Y}
    (match_ : ∀ j, j + 1 < T.n → ∀ x, ‖x - T.t (j + 1)‖ < r → f j x = f (j + 1) x)
    (hi : i < T.n) (hx : x ∈ thicken r (T.seg i)) : T.glue f x = f i x :=
  fit.idx_eq (fun j => f j x) (fun j hj => match_ j hj x) hi hx

end Fits

/-! ## Near-internality -/

section
variable {X Y : Type} {X₀ Y₀ : ℕ → Type} [Model X X₀] [Model Y Y₀]
  {s : X → 𝓡} {S : Set X} {f : Hyper ℕ → X → Y}

/-- Nearly internal gluing on a timeline, with parameters. -/
theorem niOn_idx_row (hs : NearlyInternalOn s S)
    (hf : NearlyInternalOn (fun p : Hyper ℕ × X => f p.1 p.2)
      {p | p.1 < T.n ∧ p.2 ∈ S ∧ s p.2 ∈ T.row p.1})
    (match_ : ∀ i, i + 1 < T.n → ∀ x ∈ S, s x = T.t (i + 1) → f i x = f (i + 1) x) :
    NearlyInternalOn (fun x => f (T.idx (s x)) x) S := by
  obtain ⟨s₀, hs⟩ := hs
  obtain ⟨f₀, hf⟩ := hf
  obtain ⟨g, hg⟩ := T.exists_selector
  refine ⟨fun k x => f₀ k (g k (s₀ k x), x), ?_⟩
  intro x z hz rx
  let p := fun k => (g k (s₀ k (x k)), x k)
  obtain ⟨hi, hi'⟩ := hg _ _ (hs hz rx)
  change Represents _ (f (T.idx (s z)) z)
  have e := T.idx_eq (fun i => f i z) (fun j hj => match_ j hj z hz) hi hi'
  rw [e]
  exact @hf p (_, z) ⟨hi, hz, hi'⟩ ⟨rfl, rx⟩

theorem niOn_idx (hs : NearlyInternalOn s S) (hm : MapsTo s S T.span)
    (hf : NearlyInternalOn (fun p : Hyper ℕ × X => f p.1 p.2)
      {p | p.1 < T.n ∧ p.2 ∈ S ∧ s p.2 ∈ T.seg p.1})
    (match_ : ∀ i, i + 1 < T.n → ∀ x ∈ S, s x = T.t (i + 1) → f i x = f (i + 1) x) :
    NearlyInternalOn (fun x => f (T.idx (s x)) x) S :=
  T.niOn_idx_row hs (hf.mono fun _ h => ⟨h.1, h.2.1, T.mem_seg_of_row h.1 (hm h.2.1) h.2.2⟩) match_

/-- Gluing on thickened segments. For near-internality we only need
agreement exactly at the seams, not on any collar. -/
theorem niOn_idx_thicken
    (hs : NearlyInternalOn s S) (hm : MapsTo s S (thicken r T.span))
    (hf : NearlyInternalOn (fun p : Hyper ℕ × X => f p.1 p.2)
      {p | p.1 < T.n ∧ p.2 ∈ S ∧ s p.2 ∈ thicken r (T.seg p.1)})
    (match_ : ∀ i, i + 1 < T.n → ∀ x ∈ S, s x = T.t (i + 1) → f i x = f (i + 1) x) :
    NearlyInternalOn (fun x => f (T.idx (s x)) x) S :=
  T.niOn_idx_row hs (hf.mono fun _ h =>
    ⟨h.1, h.2.1, T.mem_thicken_of_row h.1 (hm h.2.1) h.2.2⟩) match_

end

/-! ## Coordinates -/

@[simp] theorem stamp_zero (i) : T.stamp i 0 = T.t i := by simp [stamp]
@[simp] theorem stamp_one (i) : T.stamp i 1 = T.t (i + 1) := by simp [stamp, dur]

theorem phase_stamp (hi : i < T.n) (u) : T.phase i (T.stamp i u) = u := by
  rw [phase, stamp, add_sub_cancel_left, mul_div_cancel_left₀ _ (T.dur_pos hi).ne']

theorem stamp_phase (hi : i < T.n) (x) : T.stamp i (T.phase i x) = x := by
  rw [stamp, phase, mul_div_cancel₀ _ (T.dur_pos hi).ne', add_sub_cancel]

theorem phase_left (i) : T.phase i (T.t i) = 0 := by simp [phase]

theorem phase_right (hi : i < T.n) : T.phase i (T.t (i + 1)) = 1 :=
  div_self (T.dur_pos hi).ne'

theorem stamp_strictMono (hi : i < T.n) : StrictMono (T.stamp i) :=
  fun _ _ hu => add_lt_add_right (mul_lt_mul_of_pos_left hu (T.dur_pos hi)) _

theorem stamp_mem (hi : i < T.n) {u} (hu : u ∈ Icc 0 1) : T.stamp i u ∈ T.seg i := by
  have h := (T.stamp_strictMono hi).monotone
  exact ⟨by simpa using h hu.1, by simpa using h hu.2⟩

theorem phase_mem (hi : i < T.n) (hx : x ∈ T.seg i) : T.phase i x ∈ Icc 0 1 := by
  have h := T.stamp_strictMono hi
  refine ⟨h.le_iff_le.mp ?_, h.le_iff_le.mp ?_⟩
  · rw [stamp_zero, T.stamp_phase hi]; exact hx.1
  · rw [stamp_one, T.stamp_phase hi]; exact hx.2

theorem niOn_dur : NearlyInternalOn T.dur (Iio T.n) := by
  have h : NearlyInternalOn (fun i => i + 1) (Iio T.n) := by ni_hyper
  exact (T.ni.comp h fun _ h => hsucc_le h).sub (T.ni.mono Iio_subset_Iic_self)

theorem stamp_sub_stamp (i) (u v) :
    T.stamp i u - T.stamp i v = T.dur i * (u - v) := by
  simp [stamp, mul_sub]

theorem phase_sub_phase (i) (x y) :
    T.phase i x - T.phase i y = (x - y) / T.dur i := by
  rw [phase, phase, ← sub_div, sub_sub_sub_cancel_right]

theorem stamp_thicken (hi : i < T.n) {u} (hu : u ∈ thicken r (Icc 0 1)) :
    T.stamp i u ∈ thicken (‖T.dur i‖ * r) (T.seg i) := by
  obtain ⟨v, hv, h⟩ := hu
  refine ⟨_, T.stamp_mem hi hv, ?_⟩
  rw [stamp_sub_stamp, norm_mul]
  exact mul_lt_mul_of_pos_left h (norm_pos_iff.mpr (T.dur_pos hi).ne')

theorem phase_thicken (hi : i < T.n) (hx : x ∈ thicken r (T.seg i)) :
    T.phase i x ∈ thicken (r / ‖T.dur i‖) (Icc 0 1) := by
  obtain ⟨y, hy, h⟩ := hx
  refine ⟨_, T.phase_mem hi hy, ?_⟩
  rw [phase_sub_phase, norm_div]
  exact div_lt_div_of_pos_right h (norm_pos_iff.mpr (T.dur_pos hi).ne')

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  {S : Set X} {ι : X → Hyper ℕ} {f : X → 𝓡}

theorem niOn_stamp (hi : NearlyInternalOn ι S)
    (hf : NearlyInternalOn f S) (h : MapsTo ι S (Iio T.n)) :
    NearlyInternalOn (fun x => T.stamp (ι x) (f x)) S :=
  (T.ni.comp hi (h.mono_right Iio_subset_Iic_self)).add ((T.niOn_dur.comp hi h).mul hf)

theorem niOn_phase (hi : NearlyInternalOn ι S)
    (hf : NearlyInternalOn f S) (h : MapsTo ι S (Iio T.n)) :
    NearlyInternalOn (fun x => T.phase (ι x) (f x)) S :=
  (hf.sub (T.ni.comp hi (h.mono_right Iio_subset_Iic_self))).div (T.niOn_dur.comp hi h)
    fun _ hx => (T.dur_pos (h hx)).ne'

end

/-! ## Gluing derivatives -/

section
open Filter
open scoped Topology

variable (T : Timeline)

/-- Some segment through `x` extends strictly to the left
(or all the way to the start). -/
theorem left_seg {x} (hx : x ∈ T.span) :
    ∃ i, i < T.n ∧ x ∈ T.seg i ∧ (T.t i < x ∨ i = 0) := by
  obtain ⟨i, hi, hs⟩ : ∃ i, i < T.n ∧ x ∈ T.seg i := ⟨_, T.idx_lt x, T.seg_idx hx⟩
  rcases hs.1.lt_or_eq with h | rfl
  · exact ⟨_, hi, hs, .inl h⟩
  have : i = 0 ∨ ∃ j, i = j + 1 := by
    transfer k
    exact (Nat.eq_zero_or_eq_succ_pred _).imp_right fun h => ⟨_, h⟩
  rcases this with rfl | ⟨j, rfl⟩
  · exact ⟨_, hi, hs, .inr rfl⟩
  have h := (Hyper.lt_hsucc j).trans hi
  exact ⟨_, h, T.right_mem h, .inl (T.step _ h)⟩

theorem right_seg {x} (hx : x ∈ T.span) :
    ∃ i, i < T.n ∧ x ∈ T.seg i ∧ (x < T.t (i + 1) ∨ i + 1 = T.n) := by
  obtain ⟨i, hi, hs⟩ : ∃ i, i < T.n ∧ x ∈ T.seg i := ⟨_, T.idx_lt x, T.seg_idx hx⟩
  rcases hs.2.lt_or_eq with h | rfl
  · exact ⟨_, hi, hs, .inl h⟩
  rcases (Hyper.hsucc_le hi).lt_or_eq with e | e
  · exact ⟨_, e, T.left_mem e, .inl (T.step _ e)⟩
  · exact ⟨_, hi, hs, .inr e⟩

/-- Check a derivative on the segments. Works on arbitrary subsets. -/
theorem hasDerivWithinAt {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {f : 𝓡 → E} {d : E} {x : 𝓡} {J : Set 𝓡} (hJ : J ⊆ T.span) (hx : x ∈ J)
    (h : ∀ i, i < T.n → x ∈ T.seg i → HasDerivWithinAt f d (J ∩ T.seg i) x) :
    HasDerivWithinAt f d J x := by
  obtain ⟨i, hi, hxi, hℓ⟩ := T.left_seg (hJ hx)
  obtain ⟨j, hj, hxj, hr⟩ := T.right_seg (hJ hx)
  have hl : Ici (T.t i) ∈ 𝓝[J] x := by
    rcases hℓ with h | rfl
    · exact mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds h)
    · exact mem_of_superset self_mem_nhdsWithin (fun _ hy => (hJ hy).1)
  have hr' : Iic (T.t (j + 1)) ∈ 𝓝[J] x := by
    rcases hr with h | e
    · exact mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h)
    · rw [e]
      exact mem_of_superset self_mem_nhdsWithin (fun _ hy => (hJ hy).2)
  apply ((h i hi hxi).union (h j hj hxj)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, hl, hr'] with y hy hl hr
  rcases le_total y x with h | h
  · exact .inl ⟨hy, hl, h.trans hxi.2⟩
  · exact .inr ⟨hy, hxj.1.trans h, hr⟩

end

/-!
## Telescoping

Bound a secant slope by a single step's slope.
Proof idea: tilt against such a secant, which can't result in strict
monotonicity. Crucial that we have a timeline (contrast an arbitrary
hyperfinite interval: the number of apparently negligible increments
matters).
-/

section

variable (T : Timeline) {i j : Hyper ℕ}

/-- A discrete mean-value inequality, with no localization of the step. -/
theorem slope_step {f : Hyper ℕ → 𝓡} (n : NearlyInternalOn f (Iic T.n)) (ij : i < j) (hj : j ≤ T.n) :
    ∃ k, k < T.n ∧ T.dur k * ((f j - f i) / (T.t j - T.t i)) ≤ f (k + 1) - f k := by
  let c := (f j - f i) / (T.t j - T.t i)
  by_contra! h
  let S : Timeline := {
    n := T.n
    pos := T.pos
    t := fun k => T.t k * c - f k
    ni := (T.ni.mul (.const c)).sub n
    step := fun k hk => by
      rw [lt_sub_iff_add_lt, sub_add_eq_add_sub, add_sub_assoc,
        ← lt_sub_iff_add_lt', ← sub_mul]
      exact h k hk }
  have g := S.strict ij hj
  change T.t i * c - f i < T.t j * c - f j at g
  apply g.ne'
  rw [sub_eq_sub_iff_sub_eq_sub, ← sub_mul]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr (T.strict ij hj).ne')

theorem step_mono {f : Hyper ℕ → 𝓡} (n : NearlyInternalOn f (Iic T.n))
    (step : ∀ i, i < T.n → f i ≤ f (i + 1))
    (ij : i ≤ j) (hj : j ≤ T.n) :
    f i ≤ f j := by
  rcases ij.eq_or_lt with rfl | ij
  · exact le_rfl
  by_contra! h
  obtain ⟨k, hk, le⟩ := T.slope_step n.neg ij hj
  exact not_le_of_gt (mul_pos (T.dur_pos hk)
    (div_pos (sub_pos.mpr (neg_lt_neg h)) (sub_pos.mpr (T.strict ij hj))))
    (le.trans (sub_nonpos.mpr (neg_le_neg (step k hk))))

variable {X : Type} {E : ℕ → Type} [Model X E]
variable [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X E] {f : Hyper ℕ → X}

/-- Sharp-norm Lipschitz estimate along any part of the timeline. -/
theorem step_bound {L : ℝ} (n : NearlyInternalOn f (Iic T.n))
    (step : ∀ i, i < T.n → ‖f (i + 1) - f i‖ ≤ ‖T.dur i‖ * L)
    (ij : i ≤ j) (hj : j ≤ T.n) :
    ‖f j - f i‖ ≤ ‖T.t j - T.t i‖ * L := by
  rcases ij.eq_or_lt with rfl | ij
  · simp
  obtain ⟨_, _, _⟩ := ModelVectorSpace.exists_norm (Z := X) (Z₀ := E)
  obtain ⟨k, hk, h⟩ := T.slope_step (ni_cmag.after (n.sub (.const (f i)))) ij hj
  rw [sub_self, cmag_zero, sub_zero] at h
  have e := cmag_add_le (f (k + 1) - f k) (f k - f i)
  rw [sub_add_sub_cancel] at e
  have dt := sub_pos.mpr (T.strict ij hj)
  have d := T.dur_pos hk
  have l := norm_mono (mul_nonneg d.le (div_nonneg (cmag_nonneg _) dt.le))
    (h.trans (sub_le_iff_le_add.mpr e))
  rw [norm_mul, norm_div, norm_cmag, norm_cmag] at l
  exact (div_le_iff₀' (norm_pos_iff.mpr dt.ne')).mp
    ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr d.ne')).mp (l.trans (step k hk)))

theorem step_const (n : NearlyInternalOn f (Iic T.n))
    (step : ∀ i, i < T.n → f (i + 1) = f i) :
    f T.n = f 0 := by
  simpa [sub_eq_zero] using
    T.step_bound (L := 0) n (fun i hi => by rw [step i hi]; simp) T.pos.le le_rfl

end

/-! ## Uniform timelines -/

/-- Data specifying a uniform timeline. -/
structure Grid where
  n : Hyper ℕ
  poly : n.Poly
  pos : 0 < n
  a : 𝓡
  b : 𝓡
  lt : a < b

namespace Grid

variable (g : Grid)

def dur := (g.b - g.a) / g.n.colNat

def knot (i : Hyper ℕ) := g.a + g.dur * i.colNat

theorem count_pos : 0 < g.n.colNat :=
  g.poly.colNat_pos g.pos

theorem dur_pos : 0 < g.dur := div_pos (sub_pos.mpr g.lt) g.count_pos

theorem step {i} (hi : i < g.n) : g.knot (i + 1) - g.knot i = g.dur := by
  rw [knot, knot, (g.poly.mono hi.le).colNat_succ, mul_add_one,
    add_sub_add_left_eq_sub, add_sub_cancel_left]

def line : Timeline where
  n := g.n
  t := g.knot
  pos := g.pos
  ni := (NearlyInternalOn.const _).add ((NearlyInternalOn.const _).mul
    (NearlyInternalOn.colNat NearlyInternalOn.id (fun _ hi => g.poly.mono hi)))
  step _ hi := sub_pos.mp ((g.step hi).symm ▸ g.dur_pos)

theorem start : g.line.start = g.a := by
  change g.knot 0 = _
  simp [knot]

theorem stop : g.line.stop = g.b := by
  change g.knot g.n = _
  rw [knot, dur, div_mul_cancel₀ _ g.count_pos.ne', add_sub_cancel]

theorem duration {i} (hi : i < g.n) : g.line.dur i = g.dur := g.step hi

end Grid

/-- A uniform positive time grid with prescribed endpoints and
prescribed duration (in norm). -/
theorem exists_uniform {a b : 𝓡} (hab : a < b) {r : ℝ} (hr : 0 < r)
    (h : r ≤ ‖b - a‖) :
    ∃ (T : Timeline) (d : 𝓡), T.start = a ∧ T.stop = b ∧
      (∀ i, i < T.n → T.dur i = d) ∧ ‖d‖ = r ∧ T.n.Poly := by
  obtain ⟨n, hn, hpoly, hm⟩ := Hyper.exists_poly_colNat_norm ((one_le_div hr).mpr h)
  let g : Grid := ⟨n, hpoly, hn, a, b, hab⟩
  refine ⟨g.line, g.dur, g.start, g.stop, fun _ h => g.duration h, ?_, hpoly⟩
  change ‖(b - a) / n.colNat‖ = _
  rw [norm_div, hm, div_div_cancel₀ (hr.trans_le h).ne']

end Timeline
end Hyperfinite

end

end OAI.Analysis.AsymptoticField

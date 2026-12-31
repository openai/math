module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.AsymptoticField.Integer
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Step
public import OAI.Analysis.AsymptoticField.SmoothSawtooth
public import OAI.Analysis.AsymptoticField.Representatives
public import OAI.Analysis.AsymptoticField.NearlyInternalFunctions
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.ElemBasic
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.CIWidth
import OAI.Analysis.AsymptoticField.Integral
import OAI.Tactic.TinyLinarith.SmallLinearGoals

/-!
# Pattern vocabulary

Spatial and angular cutoffs for shelving probes (Paper III §§RP.d, RQ.d).
These are smooth one-variable functions with elementary amplitude,
support and profile properties. We need:

* Nesting: windows that turn completely on before the next narrower
  cutoff opens, through many levels;
* Plateau and compensation: a pulse (we use an even second difference)
  that has magnitude at most one, equals one on its central window,
  and is a derivative of the mean-zero wave `swell`;
* Normalization: unit square-integral after normalizing a window;
* Marks: arrays of disjoint windows and pockets inside a pulse plateau;
* Standard sinusoid `tone` of unit square-integral for terminal probes.
-/

open OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

/-- Nested smooth cutoffs at unit scale, with room even at level 64. -/
def hem (s : ℕ) (x : 𝓡) : 𝓡 :=
  cstep (2 * s + -200 * x)

/-- Even version. One on |x|≤1/4, supported on |x|≤1 for s≤64. -/
def bell (s : ℕ) (x : 𝓡) : 𝓡 :=
  hem s (x - 3 / 10) * hem s (-x - 3 / 10)

/-- Window centered at 0 on the 1-periodic axis. Half-length l (we'll take 0<l≤1/8). -/
def blink (l : 𝓡) (s : ℕ) (x : 𝓡) : 𝓡 :=
  bell s (cbar 1 x / l)

/-- Its normalization to integral square 1. -/
def bulb (l : 𝓡) (s : ℕ) (x : 𝓡) : 𝓡 :=
  blink l s x / csqrt (intervalIntegral 0 1 (fun t => (blink l s t) ^ 2))

/-- Mean-zero, even pulse. One on |x|≤l/16. -/
def pulse (l x : 𝓡) :=
  blink (l / 4) 0 x - (2 : 𝓡)⁻¹ * (blink (l / 4) 0 (l / 2 + x) + blink (l / 4) 0 (-(l / 2) + x))

/-- Primitive: odd; periodic so mean zero. -/
def swell (l x : 𝓡) := intervalIntegral 0 x (pulse l)

/-- Isolating radius. -/
def gap (n : 𝓡) := (8 * (n + 2))⁻¹

/-- Evenly spaced marks for indices 0..n, within [0,1/4]. -/
def mark (n i : 𝓡) := (2 * gap n) * i

/-- Radius of a subwindow marked within the pulse plateau of a swell of radius l. -/
def pocket (l n : 𝓡) := (l / 16) * gap n

/-- Its center (relative to the swell center). -/
def offset (l n i : 𝓡) := (l / 16) * mark n i

/-- Smooth sinusoid with unit square mass. -/
def tone (x : 𝓡) := csqrt 2 * ccos (2 * cpi * x)

/-! ## Cutoffs -/

/-- Nesting, as a pointwise assertion through a number of levels. -/
structure Fold (k : ℕ) (f : ℕ → 𝓡) : Prop where
  bound (i) (hi : i ≤ k) : f i ∈ Icc 0 1
  higher {i j} (h : i < j) (hj : j ≤ k) : f i ≠ 0 → f j = 1

lemma Fold.shift {k f j m} (hf : Fold k f) (hj : j + m ≤ k) :
    Fold m (fun i => f (j + i)) :=
  ⟨fun _ h => hf.bound _ (by omega), fun h hm => hf.higher (by omega) (by omega)⟩

lemma Fold.mul {k f g} (hf : Fold k f) (hg : Fold k g) :
    Fold k (fun i => f i * g i) := by
  constructor
  · intro i h
    exact ⟨mul_nonneg (hf.bound i h).1 (hg.bound i h).1,
      ProductBound.le_one (hf.bound i h).2 (hg.bound i h).1 (hg.bound i h).2⟩
  intro i j h hj hn
  rw [hf.higher h hj (left_ne_zero_of_mul hn),
    hg.higher h hj (right_ne_zero_of_mul hn), one_mul]

lemma hem_lt_index {s : ℕ} {x : 𝓡} (h : hem s x ≠ 0) : x < s / 100 := by
  by_contra! hn
  exact h (cstep_zero_of_nonpos (by tiny_linarith))

lemma fold_hem (x : 𝓡) (k : ℕ) : Fold k (hem · x) := by
  refine ⟨fun _ _ => ⟨cstep_nonneg _, cstep_le_one _⟩, ?_⟩
  intro i j h _ hi
  exact cstep_one_of_one_le (by
    have : (i : 𝓡) + 1 ≤ j := by exact_mod_cast h
    tiny_linarith [hem_lt_index hi])

lemma fold_bell (x : 𝓡) (k : ℕ) : Fold k (bell · x) :=
  (fold_hem _ k).mul (fold_hem _ k)

lemma fold_blink (l x : 𝓡) (k : ℕ) : Fold k (blink l · x) := fold_bell _ k

@[simp] lemma bell_neg (s : ℕ) (x : 𝓡) : bell s (-x) = bell s x := by
  simp [bell, mul_comm]

lemma hem_one (s : ℕ) {x : 𝓡} (h : x ≤ -(1 / 200)) : hem s x = 1 :=
  cstep_one_of_one_le (by tiny_linarith [Nat.cast_nonneg (α := 𝓡) s])

lemma hem_lt {s : ℕ} (hs : s ≤ 64) {x : 𝓡} (h : hem s x ≠ 0) : x < 64 / 100 := by
  have : (s : 𝓡) ≤ 64 := by exact_mod_cast hs
  tiny_linarith [hem_lt_index h]

lemma bell_one (s : ℕ) {x : 𝓡} (h : |x| ≤ 1 / 4) : bell s x = 1 := by
  obtain ⟨_, _⟩ := abs_le.mp h
  rw [bell, hem_one s (by tiny_linarith), hem_one s (by tiny_linarith), one_mul]

lemma bell_zero {s : ℕ} (hs : s ≤ 64) {x : 𝓡} (h : 1 ≤ |x|) : bell s x = 0 := by
  contrapose! h
  have := hem_lt hs (left_ne_zero_of_mul h)
  have := hem_lt hs (right_ne_zero_of_mul h)
  exact abs_lt.mpr ⟨by tiny_linarith, by tiny_linarith⟩

lemma blink_one {l : 𝓡} (hl : 0 < l) (s : ℕ) {x : 𝓡}
    (h : |cbar 1 x| ≤ l / 4) : blink l s x = 1 :=
  bell_one s (by rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]; tiny_linarith)

lemma blink_lt {l : 𝓡} (hl : 0 < l) {s : ℕ} (hs : s ≤ 64) {x : 𝓡}
    (h : blink l s x ≠ 0) : |cbar 1 x| < l := by
  by_contra! hn
  exact h (bell_zero hs (by rwa [abs_div, abs_of_pos hl, one_le_div hl]))

lemma regular_hem (s) : Regular (hem s) := by
  unfold Regular hem
  fun_prop

lemma jet_hem (s x) : JetBound {v | ‖v‖ ≤ 1} (hem s) x 1 := by
  exact JetBound.comp_affine_one (2 * s) (-200) (cjet_cstep _)
    (fun v h => show ‖(-200 : 𝓡) * v‖ ≤ 1 by rwa [norm_mul, norm_neg, norm_ofNat_col, one_mul])

lemma regular_bell (s) : Regular (bell s) := by
  unfold Regular bell
  exact ((regular_hem s).after (by fun_prop)).mul ((regular_hem s).after (by fun_prop))

lemma jet_bell (s x) : JetBound {v | ‖v‖ ≤ 1} (bell s) x 1 := by
  let P := {v : 𝓡 | ‖v‖ ≤ 1}
  unfold bell
  simpa [sub_eq_add_neg, add_comm] using
    (JetBound.comp_affine_one (P := P) (x := x) (-(3 / 10)) 1 (jet_hem s _)
      (fun _ h => by simpa [P] using h)).mul
      (JetBound.comp_affine_one (-(3 / 10)) (-1) (jet_hem s _)
        (fun _ h => by simpa [P] using h))

/-! ## Patterns: periodic windows and normalization -/

structure Pattern (w : ℝ) (f : 𝓡 → 𝓡) (P : ℝ) : Prop where
  period : Function.Periodic f 1
  reg : Regular f
  jet (x) : JetBound {v | ‖v‖ ≤ w} f x P

variable {l : 𝓡}

private lemma shrink {z : 𝓡} (hl : l ∈ Ioc 0 (1 / 8)) (hz : 1 ≤ z) :
    l / z ∈ Ioc 0 (1 / 8) :=
  ⟨div_pos hl.1 (zero_lt_one.trans_le hz), (div_le_self hl.1.le hz).trans hl.2⟩

private lemma le_one (hl : l ∈ Ioc 0 (1 / 8)) : l ≤ 1 := hl.2.trans (by tiny_linarith)

section
variable {s : ℕ}

lemma blink_pattern (hl : l ∈ Ioc 0 (1 / 8)) (hs : s ≤ 64) :
    Pattern ‖l‖ (blink l s) 1 := by
  have hf : Regular (fun x => bell s (x / l)) := by
    simp only [div_eq_mul_inv]
    exact (regular_bell s).after (by fun_prop)
  have hsupp (y) (hy : l < |y|) : bell s (y / l) = 0 :=
    bell_zero hs (by rw [abs_div, abs_of_pos hl.1, one_le_div hl.1]; exact hy.le)
  have hj (x) : JetBound {v | ‖v‖ ≤ ‖l‖} (fun x => bell s (x / l)) x 1 := by
    simpa only [zero_add, div_eq_inv_mul] using JetBound.comp_affine_one
      (P := {v | ‖v‖ ≤ ‖l‖}) (x := x) 0 (l⁻¹) (jet_bell s _)
      (fun v hv => show ‖l⁻¹ * v‖ ≤ 1 by
        rwa [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hl.1.ne'), mul_one])
  have h : ToFold 1 (fun y => bell s (y / l)) := ⟨l, 0, by tiny_linarith [hl.2], hsupp⟩
  exact ⟨(cbar_periodic zero_le_one).comp (fun y => bell s (y / l)), h.reg hf,
    fun _ => h.jetNorm (hj _)⟩

lemma blink_mass (hl : l ∈ Ioc 0 (1 / 8)) (hs : s ≤ 64) :
    l / 4 ≤ intervalIntegral 0 1 (fun t => (blink l s t) ^ 2) := by
  have q := shrink (z := 4) hl (by tiny_linarith)
  conv_lhs => rw [← sub_zero (l / 4), ← mul_one (l / 4 - 0)]
  refine (((blink_pattern hl hs).reg.pow 2).ni.mono (subset_univ _)).intervalIntegral_rect
    (fun _ _ => sq_nonneg _) le_rfl q.1.le (le_one q) fun t ht => ?_
  rw [blink_one hl.1 s ((abs_cbar_le 1 t).trans (by rw [abs_of_nonneg ht.1]; exact ht.2)), one_pow]

lemma bulb_pattern (hl : l ∈ Ioc 0 (1 / 8)) (hs : s ≤ 64) :
    Pattern ‖l‖ (bulb l s) ‖l‖⁻¹ := by
  let m := intervalIntegral 0 1 (fun t => (blink l s t) ^ 2)
  have hm : l / 4 ≤ m := blink_mass hl hs
  have q := shrink (z := 4) hl (by tiny_linarith)
  have hlo : l / 4 ≤ csqrt m :=
    le_of_sq_le_sq
      (by
        rw [sq_csqrt (q.1.le.trans hm), sq]
        exact (mul_le_of_le_one_right q.1.le (le_one q)).trans hm)
      (csqrt_nonneg _)
  have hn := norm_mono q.1.le hlo
  rw [norm_div, norm_ofNat_col, div_one] at hn
  change Pattern _ (fun x => blink l s x / csqrt m) _
  simp only [div_eq_mul_inv]
  have h := blink_pattern hl hs
  refine ⟨fun x => by rw [h.period], h.reg.mul (.const _), ?_⟩
  intro x
  refine ((h.jet x).mul (.const _)).mono ?_
  rw [one_mul, norm_inv]
  exact inv_anti₀ (norm_pos_iff.mpr hl.1.ne') hn

lemma bulb_mass (hl : l ∈ Ioc 0 (1 / 8)) (hs : s ≤ 64) :
    intervalIntegral 0 1 (fun t => (bulb l s t) ^ 2) = 1 := by
  let m := intervalIntegral 0 1 (fun t => (blink l s t) ^ 2)
  have hm : 0 < m := lt_of_lt_of_le (by tiny_linarith [hl.1]) (blink_mass hl hs)
  change intervalIntegral 0 1 (fun t => (blink l s t / csqrt m) ^ 2) = 1
  simp only [div_pow, sq_csqrt hm.le, div_eq_inv_mul _ m]
  rw [intervalIntegral_const_mul (((blink_pattern hl hs).reg.pow 2).ni.mono (subset_univ _))]
  exact inv_mul_cancel₀ hm.ne'

end

/-! ## Marks -/

local notation "δ" x:max => |cbar 1 x|

lemma delta_add (x y : 𝓡) : δ (x + y) ≤ δ x + δ y := by
  calc
    _ = δ (cbar 1 x + cbar 1 y) := by rw [cbar_add_cbar, cbar_cbar_add]
    _ ≤ _ := (abs_cbar_le ..).trans (abs_add_le ..)

lemma delta_neg_le (x : 𝓡) : δ (-x) ≤ δ x := by
  obtain ⟨k, hk, h⟩ := cbar_eq_add 1 x
  rw [← cbar_add_int (show (0 : 𝓡) ≤ 1 by positivity) (-x) (cInt.neg_mem hk)]
  refine (abs_cbar_le ..).trans ?_
  rw [h, mul_one, mul_one, ← neg_add, abs_neg]

lemma delta_neg (x : 𝓡) : δ (-x) = δ x :=
  le_antisymm (delta_neg_le x) (by simpa using delta_neg_le (-x))

lemma delta_sub (x y : 𝓡) : δ (x - y) ≤ δ x + δ y := by
  simpa [sub_eq_add_neg, delta_neg] using delta_add x (-y)

lemma delta_eq {x : 𝓡} (h : |x| < 1 / 2) : δ x = |x| := by
  rw [cbar_of_mem ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2⟩]

lemma regular_mark (n : 𝓡) : Regular (mark n) := by unfold Regular mark; fun_prop

section
variable {n i j x y : 𝓡}

lemma norm_gap (h : 0 ≤ n) : ‖gap n‖ = (max ‖n‖ 1)⁻¹ := by
  rw [gap, norm_inv, norm_mul, norm_add_of_nonneg h (by positivity), norm_ofNat_col,
    norm_ofNat_col, one_mul]

lemma gap_mem (h : 0 ≤ n) : gap n ∈ Ioc 0 (1 / 8) := by
  rw [gap]
  refine ⟨by positivity, ?_⟩
  rw [inv_le_comm₀ (by positivity) (by norm_num)]
  tiny_linarith

lemma pocket_mem (hl : l ∈ Ioc 0 (1 / 8)) (h : 0 ≤ n) :
    pocket l n ∈ Ioc 0 (1 / 8) :=
  let p := shrink (z := 16) hl (by tiny_linarith)
  ⟨mul_pos p.1 (gap_mem h).1, (mul_le_of_le_one_right p.1.le (le_one (gap_mem h))).trans p.2⟩

lemma mark_bound (hi : i ∈ irange 0 n) : |mark n i| < 1 / 4 := by
  obtain ⟨_, p, q⟩ := mem_irange.mp hi
  have : 0 < 8 * (n + 2) := by tiny_linarith
  rw [mark, gap, abs_of_nonneg (by positivity), mul_comm 2, mul_assoc,
    inv_mul_lt_iff₀ this]
  tiny_linarith

lemma delta_triangle (x y) : δ x ≤ δ (x - y) + δ y := by simpa using delta_add (x - y) y

private lemma isolate (hi : i ∈ irange 0 n) (hj : j ∈ irange 0 n)
    (hy : y ∈ Ioc 0 1)
    (h : δ (x - y * mark n i) < y * gap n) (h' : δ (x - y * mark n j) < y * gap n) :
    i = j := by
  have d : |mark n i - mark n j| < 1 / 2 :=
    (abs_sub ..).trans_lt (by tiny_linarith [mark_bound hi, mark_bound hj])
  have sd : |y * (mark n i - mark n j)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos hy.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy.2).trans_lt d
  have k := (delta_sub _ _).trans_lt (add_lt_add h' h)
  obtain ⟨ii, p, q⟩ := mem_irange.mp hi
  have r : 0 < 2 * gap n := by tiny_linarith [(gap_mem (p.trans q)).1]
  rw [sub_sub_sub_cancel_left, ← mul_sub, delta_eq sd, abs_mul, abs_of_pos hy.1,
    ← mul_add, mul_lt_mul_iff_right₀ hy.1, mark, mark, ← mul_sub, abs_mul,
    abs_of_pos r, ← two_mul] at k
  exact cInt_eq ii (mem_irange.mp hj).1 ((mul_lt_iff_lt_one_right r).mp k)

lemma same_mark (hi : i ∈ irange 0 n) (hj : j ∈ irange 0 n)
    {x : 𝓡} (h : δ (x - mark n i) < gap n) (h' : δ (x - mark n j) < gap n) :
    i = j :=
  isolate (x := x) hi hj (y := 1) ⟨zero_lt_one, le_rfl⟩ (by simpa) (by simpa)

lemma same_pocket (hi : i ∈ irange 0 n) (hj : j ∈ irange 0 n) (hl : l ∈ Ioc 0 (1 / 8))
    {x : 𝓡} (h : δ (x - offset l n i) < pocket l n) (h' : δ (x - offset l n j) < pocket l n) :
    i = j :=
  let p := shrink (z := 16) hl (by tiny_linarith)
  isolate hi hj ⟨p.1, le_one p⟩ h h'

lemma pocket_near (hi : i ∈ irange 0 n) (hl : 0 < l)
    {x : 𝓡} (h : δ (x - offset l n i) < pocket l n) :
    δ x ≤ l / 16 := by
  obtain ⟨_, p, q⟩ := mem_irange.mp hi
  refine (delta_triangle x _).trans ((add_le_add h.le (abs_cbar_le ..)).trans ?_)
  rw [pocket, offset, abs_mul, abs_of_pos (show 0 < l / 16 by positivity), ← mul_add]
  exact mul_le_of_le_one_right (by positivity)
    (by tiny_linarith [mark_bound hi, (gap_mem (p.trans q)).2])

end

/-! ## Pulse -/

lemma blink_even (l : 𝓡) (s : ℕ) (x : 𝓡) :
    blink l s (-x) = blink l s x := by
  rcases abs_eq_abs.mp (delta_neg x) with h | h <;> simp [blink, h, neg_div]

lemma pulse_even (l x : 𝓡) : pulse l (-x) = pulse l x := by
  simp only [pulse]
  rw [← neg_add, show l / 2 + -x = -(-(l / 2) + x) by rw [neg_add, neg_neg],
    blink_even, blink_even, blink_even, add_comm (blink _ _ _)]

lemma pulse_one (hl : l ∈ Ioc 0 (1 / 8)) {x : 𝓡} (h : δ x ≤ l / 16) :
    pulse l x = 1 := by
  obtain ⟨hl, hu⟩ := hl
  have : δ (l / 2) = l / 2 := by
    rw [delta_eq (by rw [abs_of_pos (by positivity)]; tiny_linarith),
      abs_of_pos (by positivity)]
  have e (z : 𝓡) (hz : δ (x - z) = l / 2) : blink (l / 4) 0 z = 0 := by
    by_contra hn
    tiny_linarith (α := 𝓡) [delta_sub x z, blink_lt (by positivity) (by decide) hn]
  rw [pulse, blink_one (by positivity) _ (by tiny_linarith),
    e (l / 2 + x) (by rw [sub_add_cancel_right, delta_neg, this]),
    e (-(l / 2) + x) (by rw [sub_add_cancel_right, neg_neg, this]), add_zero, mul_zero, sub_zero]

lemma pulse_bound (l x : 𝓡) : |pulse l x| ≤ 1 := by
  have h (z) := (fold_blink (l / 4) z 0).bound _ le_rfl
  obtain ⟨_, _⟩ := h x
  obtain ⟨_, _⟩ := h (l / 2 + x)
  obtain ⟨_, _⟩ := h (-(l / 2) + x)
  rw [abs_le, pulse, ← div_eq_inv_mul]
  constructor <;> tiny_linarith

lemma pulse_lt (hl : 0 < l) {x : 𝓡} (h : pulse l x ≠ 0) :
    δ x < l := by
  by_contra! hx
  have e (z) (hz : |x - z| ≤ l / 2) : blink (l / 4) 0 z = 0 := by
    by_contra hn
    tiny_linarith (α := 𝓡) [abs_cbar_le 1 (x - z), blink_lt (by positivity) (by decide) hn,
      delta_triangle x z]
  apply h
  rw [pulse, e x, e (l / 2 + x), e (-(l / 2) + x), add_zero, mul_zero, sub_zero]
  all_goals rw [abs_le]; constructor <;> tiny_linarith

private lemma core (hl : l ∈ Ioc 0 (1 / 8)) : Pattern ‖l‖ (blink (l / 4) 0) 1 := by
  have h := blink_pattern (shrink (z := 4) hl (by tiny_linarith)) (Nat.zero_le _)
  rwa [norm_div, norm_ofNat_col, div_one] at h

lemma pulse_pattern (hl : l ∈ Ioc 0 (1 / 8)) : Pattern ‖l‖ (pulse l) 1 := by
  have h := core hl
  constructor
  · intro x
    simp only [pulse, ← add_assoc, h.period _]
  · exact h.reg.sub ((RegularOn.const _).mul ((h.reg.after (by fun_prop)).add
      (h.reg.after (by fun_prop))))
  intro x
  have hp (a : 𝓡) : JetBound {v | ‖v‖ ≤ ‖l‖} (fun x => blink (l / 4) 0 (a + x)) x 1 := by
    simpa using JetBound.comp_affine_one (P := {v | ‖v‖ ≤ ‖l‖}) (x := x)
      a 1 (h.jet _) (fun _ h => by simpa using h)
  exact ((h.jet x).sub ((JetBound.const _).mul ((hp _).add (hp _)))).mono (by
    rw [max_self, norm_inv, norm_ofNat_col, inv_one, mul_one, max_self])

lemma pulse_zero_mean (hl : l ∈ Ioc 0 (1 / 8)) : intervalIntegral 0 1 (pulse l) = 0 := by
  have h := core hl
  have hn (a) : NearlyInternalOn (fun x => blink (l / 4) 0 (a + x)) (uIcc 0 1) :=
    h.reg.ni.after (by fun_prop)
  unfold pulse
  rw [intervalIntegral_sub (h.reg.ni.mono (subset_univ _))
    ((NearlyInternalOn.const _).mul ((hn _).add (hn _))),
    intervalIntegral_const_mul ((hn _).add (hn _)), intervalIntegral_add (hn _) (hn _),
    intervalIntegral_shift_period h.reg.ni h.period, intervalIntegral_shift_period h.reg.ni h.period]
  rw [← div_eq_inv_mul]
  tiny_linarith

/-! ## Swell -/

lemma deriv_swell (hl : l ∈ Ioc 0 (1 / 8)) (x) :
    HasDerivAt (swell l) (pulse l x) x :=
  hasDerivAt_intervalIntegral (pulse_pattern hl).reg.ni 0 x

lemma swell_pattern (hl : l ∈ Ioc 0 (1 / 8)) : Pattern ‖l‖ (swell l) 1 := by
  have h := pulse_pattern hl
  have z := pulse_zero_mean hl
  have p : ‖l‖ ≤ 1 := by simpa only [norm_one] using norm_mono hl.1.le (le_one hl)
  exact ⟨intervalIntegral_right_periodic h.reg.ni h.period z 0,
    regular_intervalIntegral_right h.reg 0,
    cjet_intervalIntegral_unit_period h.reg h.period z h.jet (fun _ hv => le_trans hv p)⟩

lemma swell_odd (hl : l ∈ Ioc 0 (1 / 8)) (x) :
    swell l (-x) = -swell l x := by
  simpa only [swell, pulse_even, neg_zero, neg_neg] using intervalIntegral_comp_neg (a := 0) (b := -x)
    ((pulse_pattern hl).reg.ni.mono (subset_univ _))

lemma swell_zero_mean (hl : l ∈ Ioc 0 (1 / 8)) : intervalIntegral 0 1 (swell l) = 0 := by
  have h := swell_pattern hl
  have e := intervalIntegral_neg_period h.reg.ni h.period
  simp only [swell_odd hl, intervalIntegral_neg (h.reg.ni.mono (subset_univ _))] at e
  tiny_linarith

/-! ## Tone -/

lemma tone_pattern : Pattern 1 tone 1 := by
  constructor
  · intro x
    rw [tone, tone, mul_add, mul_one, ccos_periodic]
  · exact (RegularOn.const _).mul (regular_ccos.after (by fun_prop))
  intro x
  refine ((JetBound.const _).mul (B := 1) ?_).mono ?_
  · simpa only [zero_add] using JetBound.comp_affine_one (P := {v | ‖v‖ ≤ 1}) (x := x)
      0 (2 * cpi) (cjet_ccos _)
      (fun v h => show ‖2 * cpi * v‖ ≤ 1 by
        rwa [norm_mul, norm_mul, norm_ofNat_col, norm_cpi, one_mul, one_mul])
  rw [norm_csqrt (by positivity), norm_ofNat_col, Real.sqrt_one, mul_one]

private lemma antiperiodic_intervalIntegral {f : 𝓡 → 𝓡}
    (hf : NearlyInternal f) (hp : Function.Periodic f 1)
    (a : 𝓡) (ha : ∀ x, f (a + x) = - f x) : intervalIntegral 0 1 f = 0 := by
  have h := intervalIntegral_shift_period hf hp a
  simp only [ha, intervalIntegral_neg (hf.mono (subset_univ _))] at h
  tiny_linarith

lemma tone_zero_mean : intervalIntegral 0 1 tone = 0 := by
  apply antiperiodic_intervalIntegral tone_pattern.reg.ni tone_pattern.period (1 / 2)
  intro x
  rw [tone, tone, show 2 * cpi * (1 / 2 + x) = cpi + 2 * cpi * x by ring,
    ccos_add, ccos_cpi, csin_cpi]
  ring

lemma tone_mass : intervalIntegral 0 1 (fun t => tone t ^ 2) = 1 := by
  have hf := (tone_pattern.reg.pow 2).ni
  have hc : intervalIntegral 0 1 (fun t => tone t ^ 2 - 1) = 0 := by
    refine antiperiodic_intervalIntegral (hf.sub (.const _))
      (fun x => by rw [tone_pattern.period]) (1 / 4) ?_
    have e (x : 𝓡) : tone x ^ 2 - 1 = ccos (4 * cpi * x) := by
      rw [tone, mul_pow, sq_csqrt (by norm_num),
        show 4 * cpi * x = 2 * cpi * x + 2 * cpi * x by ring, ccos_add]
      linarith [csin_sq_add_ccos_sq (2 * cpi * x)]
    intro x
    rw [e, e, show 4 * cpi * (1 / 4 + x) = cpi + 4 * cpi * x by ring, ccos_add, ccos_cpi, csin_cpi]
    ring
  rw [intervalIntegral_sub (hf.mono (subset_univ _)) (.const _), intervalIntegral_const] at hc
  simpa using sub_eq_zero.mp hc

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes

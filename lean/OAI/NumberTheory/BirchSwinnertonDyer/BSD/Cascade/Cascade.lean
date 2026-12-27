module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The tail operator

Antitone functions `f` between 0 and constant times `exp (-z)`,
and B the integral from here to infinity. Also finite lower sums,
for passing bounds through ultralimits and other integrations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cascade

open Real Set MeasureTheory Filter Topology

def decay (z : ℝ) := rexp (-z)

lemma decay_pos (z) : 0 < decay z := exp_pos _
lemma decay_nn (z) : 0 ≤ decay z := (decay_pos _).le

def B (f : ℝ → ℝ) (z : ℝ) := ∫ x in Ioi z, f x
def iter (n : ℕ) := B^[n]

variable {f g : ℝ → ℝ}

structure Fade (f : ℝ → ℝ) : Prop where
  nn (z) : 0 ≤ f z
  anti : Antitone f
  bound : ∃ c, ∀ z, f z ≤ c * decay z

lemma fade_decay : Fade decay :=
  ⟨decay_nn, fun _ _ h => exp_le_exp.mpr (neg_le_neg h), 1, fun _ => (one_mul _).ge⟩

lemma Fade.mul (hf : Fade f) {c} (hc : 0 ≤ c) : Fade (fun z => c * f z) :=
  let ⟨d,hd⟩ := hf.bound
  ⟨fun _ => mul_nonneg hc (hf.nn _), fun _ _ h => mul_le_mul_of_nonneg_left (hf.anti h) hc,
    c*d, fun z => (mul_le_mul_of_nonneg_left (hd z) hc).trans (mul_assoc ..).ge⟩

lemma Fade.add (hf : Fade f) (hg : Fade g) : Fade (fun z => f z + g z) :=
  let ⟨c,hc⟩ := hf.bound
  let ⟨d,hd⟩ := hg.bound
  ⟨fun _ => add_nonneg (hf.nn _) (hg.nn _), hf.anti.add hg.anti,
    c+d, fun z => (add_le_add (hc z) (hd z)).trans (add_mul ..).ge⟩

lemma Fade.tails (hf : Fade f) (z) : IntegrableOn f (Ioi z) := by
  obtain ⟨c,hc⟩ := hf.bound
  apply ((integrableOn_exp_neg_Ioi z).const_mul c).mono' hf.anti.measurable.aestronglyMeasurable
  exact .of_forall fun y => (Real.norm_of_nonneg (hf.nn y)).le.trans (hc y)

lemma B_decay : B decay = decay := funext integral_exp_neg_Ioi

lemma B_le (hf : Fade f) (hg : Fade g) (h : ∀ z, f z ≤ g z) (z) : B f z ≤ B g z :=
  integral_mono (hf.tails z) (hg.tails z) h

lemma B_mul (c : ℝ) (f) : B (fun z => c * f z) = fun z => c * B f z :=
  funext fun _ => integral_const_mul c f

lemma fade_B (hf : Fade f) : Fade (B f) := by
  obtain ⟨c,hc⟩ := hf.bound
  have hc' : 0 ≤ c := nonneg_of_mul_nonneg_left ((hf.nn _).trans (hc 0)) (decay_pos _)
  refine ⟨fun _ => integral_nonneg hf.nn, fun _ _ h => setIntegral_mono_set (hf.tails _)
    (.of_forall hf.nn) (.of_forall fun _ => lt_of_le_of_lt h), c, ?_⟩
  simpa only [B_mul,B_decay] using B_le hf (fade_decay.mul hc') hc

lemma iter_succ (n : ℕ) (f) : iter (n + 1) f = iter n (B f) := rfl

lemma iter_le (n) (hf : Fade f) (hg : Fade g) (h : ∀ z, f z ≤ g z) :
    ∀ z, iter n f z ≤ iter n g z := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih => exact ih (fade_B hf) (fade_B hg) (B_le hf hg h)

lemma iter_decay (n) : iter n decay = decay := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_succ,B_decay,ih]

lemma iter_mul (n) (c : ℝ) (f) :
    iter n (fun z => c * f z) = fun z => c * iter n f z := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [iter_succ,iter_succ,B_mul,ih]

lemma iter_add (n) (hf : Fade f) (hg : Fade g) :
    iter n (fun z => f z + g z) = fun z => iter n f z + iter n g z := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ,iter_succ,iter_succ, ← ih (fade_B hf) (fade_B hg)]
    congr 1; exact funext fun z => integral_add (hf.tails z) (hg.tails z)

private lemma antitone_ends (hf : Antitone f) {x y : ℝ} (h : x ≤ y) :
    (∫ z in x..y, f z) ∈ Icc ((y-x)*f y) ((y-x)*f x) := by
  simp only [← smul_eq_mul, ← intervalIntegral.integral_const]
  exact ⟨intervalIntegral.integral_mono_on h intervalIntegrable_const hf.intervalIntegrable
    (fun _ hz => hf hz.2),
    intervalIntegral.integral_mono_on h hf.intervalIntegrable intervalIntegrable_const
    (fun _ hz => hf hz.1)⟩

private lemma diff (hf : Fade f) {x y : ℝ} (h : x < y) :
    B f x - B f y ∈ Icc ((y-x)*f y) ((y-x)*f x) := by
  rw [B,B, ← Ioc_union_Ioi_eq_Ioi h.le, setIntegral_union _
    measurableSet_Ioi ((hf.tails x).mono_set Ioc_subset_Ioi_self) (hf.tails y),
    add_sub_cancel_right, ← intervalIntegral.integral_of_le h.le]
  · exact antitone_ends hf.anti h.le
  · exact disjoint_left.mpr fun z hz hz' => not_lt_of_ge hz.2 hz'

lemma of_B_eq (hf : Fade f) (hg : Fade g) (c : Continuous g) (h : B f = B g) :
    f = g := by
  funext z
  apply le_antisymm
  · apply ge_of_tendsto (c.continuousWithinAt (x := z) (s := Iio z))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact le_of_mul_le_mul_left ((diff hf hx).1.trans (h ▸ (diff hg hx).2)) (sub_pos.mpr hx)
  · apply le_of_tendsto (c.continuousWithinAt (x := z) (s := Ioi z))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact le_of_mul_le_mul_left ((diff hg hx).1.trans (h ▸ (diff hf hx).2)) (sub_pos.mpr hx)

lemma of_iter_eq_decay (hf : Fade f) {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : iter n f = fun z => c * decay z) :
    f = fun z => c * decay z := by
  induction n generalizing f with
  | zero => exact h
  | succ n ih =>
    apply of_B_eq hf (fade_decay.mul hc) (by unfold decay; fun_prop)
    rw [B_mul, B_decay]
    exact ih (fade_B hf) h

/-! ## Finite sums -/

/-- Uniform grid, right endpoints, step h. -/
def right (a h : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, h * f (a + h*(k+1))

lemma right_le (a) {h} (hh : 0 ≤ h) (n) (hfg : ∀ z, f z ≤ g z) :
    right a h n f ≤ right a h n g :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hfg _) hh

lemma right_const (a h n c) : right a h n (fun _ => c) = (h*n)*c := by
  simp [right]; ring

lemma right_add (a h n f g) :
    right a h n (fun z => f z + g z) = right a h n f + right a h n g := by
  simp only [right,mul_add,Finset.sum_add_distrib]

lemma right_mul (a h n c f) :
    right a h n (fun z => c * f z) = c * right a h n f := by
  rw [right,right,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

lemma right_succ (a h n f) :
    right a h (n+1) f = right a h n f + h * f (a + h*(n+1)) :=
  Finset.sum_range_succ _ n

lemma right_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ}
    (hF : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (a h n) :
    Tendsto (fun i => right a h n (F i)) l (𝓝 (right a h n f)) :=
  tendsto_finsetSum _ (fun _ _ => (hF _).const_mul h)

lemma fade_zero : Fade (fun _ => 0) := by
  simpa using fade_decay.mul (c := 0) le_rfl

lemma iter_zero (n) : iter n (fun _ => 0) = fun _ => 0 := by
  simpa using iter_mul n 0 decay

lemma fade_right (a) {h} (hh : 0 ≤ h) (n) {F : ℝ → ℝ → ℝ} (hF : ∀ t, Fade (F t)) :
    Fade (fun z => right a h n (fun t => F t z)) := by
  induction n with
  | zero => simpa [right] using fade_zero
  | succ n ih => simp_rw [right_succ]; exact ih.add ((hF _).mul hh)

lemma iter_right (k a) {h} (hh : 0 ≤ h) (n) {F : ℝ → ℝ → ℝ} (hF : ∀ t, Fade (F t)) :
    iter k (fun z => right a h n (fun t => F t z)) =
      fun z => right a h n (fun t => iter k (F t) z) := by
  induction n with
  | zero => simpa [right] using iter_zero k
  | succ n ih =>
    simp_rw [right_succ]
    rw [iter_add _ (fade_right a hh n hF) ((hF _).mul hh), ih, iter_mul]

lemma right_bounds (hf : Antitone f) (a) {h} (hh : 0 ≤ h) (n : ℕ) :
    (∫ x in a..a+h*n, f x) - right a h n f ∈ Icc 0 (h * (f a - f (a+h*n))) := by
  induction n with
  | zero => simp [right]
  | succ n ih =>
    have span : a+h*(n+1) - (a+h*n) = h := by ring
    have ends := antitone_ends hf (sub_nonneg.mp (span.symm ▸ hh))
    rw [span] at ends
    rw [Nat.cast_succ,right_succ, ← intervalIntegral.integral_add_adjacent_intervals
      (b := a + h*n) hf.intervalIntegrable hf.intervalIntegrable]
    constructor
    · linear_combination ih.1 + ends.1
    · linear_combination ih.2 + ends.2

lemma right_lower (hf : Antitone f) {a h : ℝ} (hh : 0 ≤ h) {b : ℝ} {n : ℕ} (span : h*n = b - a) :
    right a h n f ≤ ∫ x in a..b, f x := by
  simpa only [span,add_sub_cancel] using sub_nonneg.mp (right_bounds hf a hh n).1

lemma right_upper (hf : Monotone f) {a h : ℝ} (hh : 0 ≤ h) {b : ℝ} {n : ℕ} (span : h*n = b - a) :
    (∫ x in a..b, f x) ≤ right a h n f := by
  simpa [right] using right_lower (f := fun x => -f x) hf.neg hh span

lemma integral_le_of_right (hf : Antitone f) {a b c : ℝ} (hab : a < b)
    (bound : ∀ h : ℝ, 0 < h → ∀ n : ℕ, h*n = b - a → right a h n f ≤ c) :
    (∫ x in a..b, f x) ≤ c := by
  have lim : Tendsto (fun n : ℕ => (b-a)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim' := (lim.mul_const (f a - f b)).const_add c
  rw [zero_mul, add_zero] at lim'
  apply ge_of_tendsto lim'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have step := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  have span := div_mul_cancel₀ (b-a) (Nat.cast_pos.mpr hn).ne'
  have hi := (right_bounds hf a step.le n).2
  rw [span,add_sub_cancel] at hi
  exact (sub_le_iff_le_add'.mp hi).trans (add_le_add (bound _ step n span) le_rfl)

lemma B_le_of_right (hf : Fade f) {z c : ℝ}
    (bound : ∀ h : ℝ, 0 < h → ∀ n : ℕ, right z h n f ≤ c) : B f z ≤ c :=
  le_of_tendsto (intervalIntegral_tendsto_integral_Ioi z (hf.tails z) tendsto_id)
    ((eventually_gt_atTop z).mono fun _ h =>
      integral_le_of_right hf.anti h (fun _ hh _ _ => bound _ hh _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Cascade

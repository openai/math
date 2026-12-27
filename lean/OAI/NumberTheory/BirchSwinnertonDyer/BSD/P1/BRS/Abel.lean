module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.High
public import Mathlib.NumberTheory.AbelSummation

/-!
# Weak decay of samples suffices: quantitative partial summation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open MeasureTheory

def cum (b : ℕ → ℂ) (x : ℝ) := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, b n

lemma measurable_cum (b : ℕ → ℂ) : Measurable (cum b) :=
  (measurable_of_countable (fun N => ∑ n ∈ Finset.Icc 1 N, b n)).comp
    (show Monotone (Nat.floor : ℝ → ℕ) from Nat.floor_mono).measurable

def loss (x : ℝ) := (1 + Real.log x)^2

def rate (a x : ℝ) := x ^ (-a) * loss x

def cost (a : ℝ) := (1 + 2/a)^2

variable {a x y : ℝ}

lemma loss_nonneg (x : ℝ) : 0 ≤ loss x := sq_nonneg _
lemma cost_nonneg (a : ℝ) : 0 ≤ cost a := sq_nonneg _

lemma loss_bound (ha : 0 < a) (hx : 1 ≤ x) : loss x ≤ cost a * x ^ a := by
  have x0 := zero_lt_one.trans_le hx
  have := Real.log_nonneg hx
  unfold loss cost
  calc
    _ ≤ ((1 + 2/a) * x^(a/2))^2 := by
      gcongr
      rw [add_mul, one_mul, show 2/a * x^(a/2) = x^(a/2)/(a/2) by ring]
      exact add_le_add (Real.one_le_rpow hx (by positivity))
        (Real.log_le_rpow_div x0.le (by positivity))
    _ = _ := by rw [mul_pow, sq (x ^ _), ← Real.rpow_add x0, add_halves]

lemma loss_two (ha : 0 < a) (hx : 1 ≤ x) (hy : x ≤ y) :
    loss y ≤ loss x * (cost a * (y ^ a * x ^ (-a))) := by
  have xp := zero_lt_one.trans_le hx
  have yp := xp.trans_le hy
  have h := (one_le_div xp).mpr hy
  rw [Real.rpow_neg xp.le, ← div_eq_mul_inv _ (x ^ a), ← Real.div_rpow yp.le xp.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (loss_bound ha h) (loss_nonneg _))
  rw [loss, loss, loss, ← mul_pow]
  have := Real.log_nonneg (hx.trans hy)
  gcongr
  rw [Real.log_div yp.ne' xp.ne']
  nlinarith [Real.log_nonneg hx, Real.log_le_log xp hy]

lemma rate_nonneg (hx : 0 ≤ x) (a : ℝ) : 0 ≤ rate a x :=
  mul_nonneg (by positivity) (loss_nonneg _)

lemma rate_bound (ha : 0 < a) (hx : 1 ≤ x) : rate a x ≤ cost a := by
  unfold rate
  have xp := zero_lt_one.trans_le hx
  grw [loss_bound ha hx]
  rw [mul_left_comm, ← Real.rpow_add xp, neg_add_cancel, Real.rpow_zero, mul_one]

lemma rate_zero (ha : 0 < a) : Tendsto (rate a) atTop (𝓝 0) := by
  apply squeeze_zero' ((eventually_ge_atTop 0).mono fun _ hx => rate_nonneg hx a) _
    (by simpa using (tendsto_rpow_neg_atTop (half_pos ha)).mul_const (cost (a/2)) :
      Tendsto (fun x : ℝ => x ^ (-(a/2)) * cost (a/2)) atTop (𝓝 0))
  filter_upwards [eventually_ge_atTop 1] with x hx
  have xp := zero_lt_one.trans_le hx
  unfold rate
  grw [loss_bound (half_pos ha) hx]
  rw [mul_left_comm, ← Real.rpow_add xp, show -a+a/2 = -(a/2) by ring, mul_comm]

/-- A square-root times log squared bound on partial sums. -/
structure Cancellation (b : ℕ → ℂ) (C : ℝ) : Prop where
  zero : b 0 = 0
  nn : 0 ≤ C
  bound (x : ℝ) (hx : 1 ≤ x) : ‖cum b x‖ ≤ C * Real.sqrt x * loss x

/-- Test function to pair with a sequence with cancellation; a > 0
means faster decay than the inverse square root. -/
structure Test (f : ℝ → ℂ) (a M : ℝ) : Prop where
  nn : 0 ≤ M
  diff (x : ℝ) : 1 ≤ x → DifferentiableAt ℝ f x
  val (x : ℝ) : 1 ≤ x → ‖f x‖ ≤ M * x ^ (-a-1/2)
  der (x : ℝ) : 1 ≤ x → ‖deriv f x‖ ≤ M * x ^ (-a-1/2-1)

/-- The value to which the pairing sums converge, via partial summation. -/
def abel (b : ℕ → ℂ) (f : ℝ → ℂ) := -∫ t in Ioi 1, deriv f t * cum b t

namespace Cancellation

variable {b : ℕ → ℂ} {C M : ℝ} {f : ℝ → ℂ}

lemma power (h : Cancellation b C) (ha : 0 < a) :
    Power (cum b) (C * cost a) (1/2 + a) := by
  have := h.nn
  refine ⟨mul_nonneg this (cost_nonneg _), (measurable_cum b).aestronglyMeasurable, fun x hx => ?_⟩
  have xp := zero_lt_one.trans hx
  grw [h.bound x hx.le, loss_bound ha hx.le]
  rw [Real.rpow_add xp, Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

private lemma point (h : Cancellation b C) (ha : 0 < a) (t : Test f a M)
    (hx : 1 ≤ x) (y : ℝ) (hy : x < y) :
    ‖deriv f y * cum b y‖ ≤
      (C * cost (a/2) * M * rate (a/2) x) * y ^ (-(a/2)-1) := by
  have := t.nn
  have := h.nn
  have yl := hx.trans hy.le
  have yp := zero_lt_one.trans_le yl
  rw [norm_mul]
  grw [t.der y yl, h.bound y yl, loss_two (half_pos ha) hx hy.le]
  rw [Real.sqrt_eq_rpow, rate,
    show -(a/2)-1 = (-a-1/2-1) + 1/2 + a/2 by ring, Real.rpow_add yp, Real.rpow_add yp]
  exact le_of_eq (by ring)

private lemma integrable (h : Cancellation b C) (ha : 0 < a) (t : Test f a M) :
    IntegrableOn (fun y => deriv f y * cum b y) (Ioi 1) :=
  ((integrableOn_Ioi_rpow_of_lt (show -(a/2)-1 < -1 by linarith)
    zero_lt_one).integrable.const_mul _).mono'
    ((measurable_deriv f).mul (measurable_cum b)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono (h.point ha t le_rfl))

private lemma tail_integral (h : Cancellation b C) (ha : 0 < a) (t : Test f a M) (hx : 1 ≤ x) :
    ‖∫ y in Ioi x, deriv f y * cum b y‖ ≤
      C * (cost (a/2) / (a/2)) * M * rate a x := by
  have xp := zero_lt_one.trans_le hx
  refine (integral_bound xp (half_pos ha) (h.point ha t hx)).trans ?_
  unfold rate
  rw [show -a = -(a/2) + -(a/2) by ring, Real.rpow_add xp]
  exact le_of_eq (by ring)

lemma norm_abel_le (h : Cancellation b C) (ha : 0 < a) (t : Test f a M) :
    ‖abel b f‖ ≤ C * (cost (a/2) / (a/2)) * M := by
  simpa [abel, rate, loss] using h.tail_integral ha t le_rfl

lemma sum_zero {g : ℕ → ℂ} (h : g 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, g n = ∑ n ∈ Finset.Icc 1 N, g n := by
  rw [show Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) by ext; simp; omega]
  simp [h]

/-- Quantitative partial summation. -/
lemma tail (h : Cancellation b C) (ha : 0 < a) (t : Test f a M) (hx : 1 ≤ x) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * b n) - abel b f‖ ≤
      (C * (1 + cost (a/2) / (a/2))) * M * rate a x := by
  have fd : IntegrableOn (deriv f) (Icc 1 x) := by
    apply (integrableOn_const (C := M) isCompact_Icc.measure_ne_top).integrable.mono'
      (measurable_deriv f).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact (t.der y hy.1).trans (mul_le_of_le_one_right t.nn
      (Real.rpow_le_one_of_one_le_of_nonpos hy.1 (by linarith)))
  have e := sum_mul_eq_sub_integral_mul₀ b h.zero x (fun y hy => t.diff y hy.1) fd
  rw [sum_zero (by simp [h.zero])] at e
  simp only [sum_zero h.zero] at e
  change _ = f x * cum b x - ∫ y in Ioc 1 x, deriv f y * cum b y at e
  have hi := h.integrable ha t
  rw [e, abel, ← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi hx)), sub_neg_eq_add, ← add_assoc, sub_add_cancel]
  have xp := zero_lt_one.trans_le hx
  have g : ‖f x * cum b x‖ ≤ C * M * rate a x := by
    have := t.nn
    rw [norm_mul]
    grw [t.val x hx, h.bound x hx]
    conv_rhs => rw [rate, ← sub_add_cancel (-a) (1/2), Real.rpow_add xp]
    rw [Real.sqrt_eq_rpow]
    exact le_of_eq (by ring)
  grw [norm_add_le, g, h.tail_integral ha t hx]
  exact le_of_eq (by ring)

lemma tendsto (h : Cancellation b C) (ha : 0 < a) (t : Test f a M) :
    Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * b n) atTop (𝓝 (abel b f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun _ hx => h.tail ha t hx)
  simpa only [mul_zero] using (rate_zero ha).const_mul (C * (1 + cost (a/2) / (a/2)) * M)

end Cancellation

def dpow (w : ℂ) (x : ℝ) : ℂ := (x : ℂ) ^ (-(w/2))

/-- Our Dirichlet series (exponent w/2; coefficients b).
Defined via partial summation, as convergence needn't be absolute. -/
def series (b : ℕ → ℂ) (w : ℂ) := abel b (dpow w)

def sectionSum (b : ℕ → ℂ) (X : ℝ) (w : ℂ) :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, dpow w n * b n

variable {w : ℂ} {b : ℕ → ℂ} {C c : ℝ}

lemma dpow_deriv (hx : 0 < x) (w : ℂ) :
    HasDerivAt (dpow w) ((-(w/2)) * (x : ℂ) ^ (-(w/2)-1)) x := by
  unfold dpow
  by_cases e : -(w/2) = 0
  · simpa [e] using hasDerivAt_const x (1 : ℂ)
  · exact hasDerivAt_ofReal_cpow_const hx.ne' e

lemma dpow_test (hw : c ≤ w.re) :
    Test (dpow w) ((c-1)/2) (1 + ‖w‖) where
  nn := by positivity
  diff x hx := (dpow_deriv (zero_lt_one.trans_le hx) _).differentiableAt
  val x hx := by
    have xp := zero_lt_one.trans_le hx
    rw [dpow, norm_cpow_eq_rpow_re_of_pos xp, neg_re, div_ofNat_re]
    apply le_trans _ (le_mul_of_one_le_left (by positivity) (by simp))
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  der x hx := by
    have xp := zero_lt_one.trans_le hx
    rw [(dpow_deriv xp _).deriv, norm_mul, norm_neg, norm_div, Complex.norm_ofNat,
      norm_cpow_eq_rpow_re_of_pos xp, sub_re, neg_re, div_ofNat_re, one_re]
    gcongr <;> linarith [norm_nonneg w]

lemma series_high (b : ℕ → ℂ) :
    series b = fun w => w/2 * high (cum b) (w/2) := by
  ext1 w
  unfold series abel high
  rw [← integral_const_mul, ← integral_neg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [(dpow_deriv (zero_lt_one.trans hx) _).deriv]
  ring

namespace Cancellation

lemma analyticAt_series (h : Cancellation b C) (hw : 1 < w.re) :
    AnalyticAt ℂ (series b) w := by
  have p := h.power (a := (w.re - 1)/4) (by linarith)
  rw [series_high]
  exact AnalyticAt.mul (by fun_prop) (AnalyticAt.fun_comp
    (p.analyticAt_high (by rw [div_ofNat_re]; linarith)) (by fun_prop))

lemma tendsto_series (h : Cancellation b C) (hw : 1 < w.re) :
    Tendsto (fun X => sectionSum b X w) atTop (𝓝 (series b w)) :=
  h.tendsto (by linarith) (dpow_test le_rfl)

lemma bounds (h : Cancellation b C) (hc : 1 < c) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, c ≤ w.re →
      ‖series b w‖ ≤ A * (1 + ‖w‖) ∧
      ∀ X : ℝ, 1 ≤ X → ‖sectionSum b X w‖ ≤ A * (1 + ‖w‖) := by
  let a := (c-1)/2
  have ap : 0 < a := by unfold a; linarith
  have := h.nn
  let D := cost (a/2)/(a/2)
  have dp : 0 ≤ D := div_nonneg (cost_nonneg _) (by positivity)
  let E := C * (1 + D) * cost a
  have ep : 0 ≤ E := mul_nonneg (by positivity) (cost_nonneg _)
  refine ⟨E + C * D, by positivity, fun w hw => ?_⟩
  rw [add_mul]
  have s : ‖series b w‖ ≤ C * D * (1 + ‖w‖) := h.norm_abel_le ap (dpow_test hw)
  refine ⟨s.trans (le_add_of_nonneg_left (by positivity)), fun X hx => ?_⟩
  rw [← sub_add_cancel (sectionSum b X w) (series b w)]
  apply (norm_add_le ..).trans
  refine add_le_add ((h.tail ap (dpow_test hw) hx).trans ?_) s
  change C * (1 + D) * _ * rate a X ≤ _
  grw [rate_bound ap hx]
  exact le_of_eq (by unfold E; ring)

end Cancellation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

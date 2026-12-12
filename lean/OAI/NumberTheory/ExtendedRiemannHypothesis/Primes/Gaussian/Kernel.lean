module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian kernels

The real-space density and the contour-shift kernel for variance `v`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

open Filter MeasureTheory Set
open scoped Real Topology ComplexConjugate

variable {v : ℝ}

/-- Centered Gaussian density of variance `v` (for `v > 0`). -/
def density (v x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (2 * v)) / Real.sqrt (2 * π * v)

lemma density_nonneg (v x : ℝ) : 0 ≤ density v x := by
  unfold density
  positivity

lemma continuous_density (v : ℝ) : Continuous (density v) := by
  unfold density
  fun_prop

lemma integral_density (hv : 0 < v) : ∫ x, density v x = 1 := by
  unfold density
  rw [integral_div,
    show (fun x => Real.exp (-x ^ 2 / (2 * v))) =
      (fun x => Real.exp (-(1 / (2 * v)) * x ^ 2)) by funext; congr 1; ring,
    integral_gaussian, show π / (1 / (2 * v)) = 2 * π * v by field_simp,
    div_self (by positivity)]

lemma integrable_density (hv : 0 < v) : Integrable (density v) := by
  by_contra hn
  exact zero_ne_one ((integral_undef hn).symm.trans (integral_density hv))

lemma density_le_exp (hv : 1 ≤ v) (x : ℝ) :
    density v x ≤ Real.exp (-x ^ 2 / (2 * v)) := by
  apply div_le_self (by positivity)
  rw [Real.one_le_sqrt]
  nlinarith [Real.two_le_pi]

lemma density_le_one (hv : 1 ≤ v) (x : ℝ) : density v x ≤ 1 := by
  refine (density_le_exp hv x).trans ?_
  exact Real.exp_le_one_iff.mpr <|
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by linarith)

/-- Kernel paired with the prime Dirichlet series. -/
def kernel (v t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((z - 1) * t + (v : ℂ) / 2 * (z - 1) ^ 2)

lemma differentiable_kernel (v t : ℝ) : Differentiable ℂ (kernel v t) := by
  unfold kernel
  fun_prop

lemma norm_kernel (v t : ℝ) (z : ℂ) :
    ‖kernel v t z‖ = Real.exp ((z.re - 1) * t +
      v / 2 * ((z.re - 1) ^ 2 - z.im ^ 2)) := by
  simp [kernel, Complex.norm_exp, pow_two]

open Complex (I)

private lemma normalization (hv : 0 < v) :
    ((π : ℂ) / -(- (v : ℂ) / 2)) ^ ((1 : ℂ) / 2) =
      (2 * π : ℂ) / Real.sqrt (2 * π * v) := by
  have h : Real.sqrt (π / -(-v / 2)) = (2 * π) / Real.sqrt (2 * π * v) := by
    rw [show π / -(-v / 2) = (2 * π) ^ 2 / (2 * π * v) by field_simp,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hs := congrArg Complex.ofReal h
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by rw [neg_div, neg_neg]; positivity)] at hs
  push_cast at hs
  exact hs

/-- Inversion on `Re z = 2`, by completing the square. -/
lemma inversion (hv : 0 < v) (t x : ℝ) :
    (∫ y : ℝ, Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I)) =
      (2 * π : ℂ) * density v (x - t) := by
  have hexp (y : ℝ) :
      Complex.exp ((1 - (2 + y * I)) * x) * kernel v t (2 + y * I) =
        Complex.exp ((-(v : ℂ) / 2) * y ^ 2 +
          ((t : ℂ) - x + v) * I * y + ((t : ℂ) - x + (v : ℂ) / 2)) := by
    rw [kernel, ← Complex.exp_add]
    congr 1
    linear_combination (v : ℂ) / 2 * (y : ℂ) ^ 2 * Complex.I_sq
  simp_rw [hexp]
  rw [integral_cexp_quadratic (by simp; linarith), normalization hv, density]
  push_cast
  rw [mul_pow, Complex.I_sq, div_mul_eq_mul_div, mul_div_assoc]
  congr 3
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

/-! ## Smoothing an interval -/

def weight (b v x : ℝ) : ℝ := ∫ y in (0 : ℝ)..b, density v (x - y)

lemma weight_nonneg {b : ℝ} (hb : 0 ≤ b) (v x : ℝ) : 0 ≤ weight b v x :=
  intervalIntegral.integral_nonneg hb (fun _ _ => density_nonneg _ _)

lemma weight_eq (b v x : ℝ) :
    weight b v x = ∫ y in x - b..x, density v y := by
  simp [weight]

lemma weight_lipschitz (hv : 1 ≤ v) (b x y : ℝ) :
    |weight b v x - weight b v y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have hi := (continuous_density v).intervalIntegrable (μ := volume)
  have bound {s t : ℝ} (hst : s ≤ t) :
      (∫ u in s..t, density v u) ∈ Icc 0 (t - s) := by
    refine ⟨intervalIntegral.integral_nonneg hst (fun _ _ => density_nonneg _ _), ?_⟩
    simpa using intervalIntegral.integral_mono_on hst (hi _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) (fun _ _ => density_le_one hv _)
  rw [weight_eq, weight_eq,
    intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _),
    abs_of_nonpos (sub_nonpos.mpr h)]
  obtain ⟨h₁, h₂⟩ := bound h
  obtain ⟨h₃, h₄⟩ := bound (sub_le_sub_right h b)
  rw [abs_le]
  constructor <;> linarith

lemma weight_periodic_sum {b : ℝ} (hb : 0 ≤ b) (hv : 0 < v) (x : ℝ) (s : Finset ℤ) :
    ∑ k ∈ s, weight b v (x + k * b) ≤ 1 := by
  let I (k : ℤ) := Ioc (x + k * b - b) (x + k * b)
  have hw (k : ℤ) : weight b v (x + k * b) = ∫ y in I k, density v y := by
    rw [weight_eq, intervalIntegral.integral_of_le (sub_le_self _ hb)]
  have hd {i j : ℤ} (hij : i < j) : Disjoint (I i) (I j) := by
    have h : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    rw [Set.disjoint_left]
    intro y hyi hyj
    linarith [hyi.2, hyj.1, mul_le_mul_of_nonneg_right h hb]
  have hi := integrable_density hv
  simp_rw [hw]
  rw [← integral_biUnion_finset s (fun _ _ => measurableSet_Ioc) ?_
      (fun _ _ => hi.integrableOn), ← integral_density hv]
  · exact setIntegral_le_integral hi (Eventually.of_forall (density_nonneg v))
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim hd fun h => (hd h).symm

def intervalFactor (b : ℝ) (z : ℂ) : ℂ := ∫ y : ℝ in 0..b, Complex.exp ((z - 1) * y)

lemma intervalFactor_one (b : ℝ) : intervalFactor b 1 = b := by
  simp [intervalFactor]

lemma intervalFactor_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.re < 1) :
    intervalFactor b z ≠ 0 := by
  have h : z - 1 ≠ 0 := sub_ne_zero.mpr (fun e => by rw [e] at hz; simp at hz)
  rw [intervalFactor, integral_exp_mul_complex h, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero]
  refine div_ne_zero (sub_ne_zero.mpr ?_) h
  have hlt : ‖Complex.exp ((z - 1) * b)‖ < 1 := by
    simpa [Complex.norm_exp] using mul_neg_of_neg_of_pos (sub_neg.mpr hz) hb
  intro e
  simp [e] at hlt

lemma intervalFactor_conj {b : ℝ} (hb : 0 ≤ b) (z : ℂ) :
    intervalFactor b (conj z) = conj (intervalFactor b z) := by
  simp [intervalFactor, intervalIntegral.integral_of_le hb, ← integral_conj, ← Complex.exp_conj]

lemma intervalFactor_pos {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z.im = 0) :
    0 < (intervalFactor b z).re := by
  change 0 < Complex.reCLM (intervalFactor b z)
  rw [intervalFactor, ← Complex.reCLM.intervalIntegral_comp_comm]
  · apply intervalIntegral.integral_pos hb (by fun_prop)
    · intro x _
      simpa [Complex.exp_re, hz] using (Real.exp_pos ((z.re - 1) * x)).le
    · exact ⟨0, left_mem_Icc.mpr hb.le, by simp⟩
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma integral_residue_kernel (b v t : ℝ) (z r : ℂ) :
    ∫ y in (0 : ℝ)..b, (r * kernel v (t + y) z).re =
      (r * intervalFactor b z * kernel v t z).re := by
  change ∫ y in (0 : ℝ)..b, Complex.reCLM (r * kernel v (t + y) z) = Complex.reCLM _
  rw [Complex.reCLM.intervalIntegral_comp_comm]
  · congr 1
    rw [intervalFactor, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun y _ => ?_
    rw [kernel, kernel, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
    ring_nf
  · refine Continuous.intervalIntegrable ?_ _ _
    unfold kernel
    fun_prop

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian

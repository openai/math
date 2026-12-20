module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option autoImplicit false
@[expose] public noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology

namespace OAI.NumberTheory.BSD.C02.LA

lemma mgf_conv (μ ν : Measure ℝ) [SFinite μ] [SFinite ν] (t : ℝ) :
    mgf id (μ ∗ ν) t = mgf id μ t * mgf id ν t := by
  rw [mgf, Measure.conv, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [id_eq, mul_add, Real.exp_add]
  exact integral_prod_mul (fun x => Real.exp (t * x)) (fun x => Real.exp (t * x))

private lemma cosh_bound (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum (Finset.range 2) (by
    intro i _
    rw [pow_mul]
    positivity)
  rw [(Real.hasSum_cosh x).tsum_eq] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

lemma cosh_mgf_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : Integrable (fun x : ℝ => x ^ 2) μ)
    (hi : ∀ t : ℝ, Integrable (fun x => Real.exp (t * x)) μ)
    (t : ℝ) :
    1 + (∫ x : ℝ, x ^ 2 ∂μ) * t ^ 2 / 2 ≤ (mgf id μ t + mgf id μ (-t)) / 2 := by
  have hm : Integrable (fun x : ℝ => x ^ 2 * t ^ 2 / 2) μ :=
    (hs.mul_const _).div_const _
  have h := integral_mono ((integrable_const (1 : ℝ)).add hm)
    (((hi t).add (hi (-t))).div_const 2) (by
      intro x
      simpa [← mul_pow, Real.cosh_eq, mul_comm x] using cosh_bound (t * x))
  simpa only [Pi.add_apply, integral_add (integrable_const _) hm, integral_div,
    integral_add (hi t) (hi (-t)), integral_mul_const, integral_const,
    probReal_univ, one_smul, mgf, id_eq] using h

private lemma exp_of_bisect (x : ℝ) (hx : 0 ≤ x) (s : ℕ → ℝ)
    (hsq : ∀ k, (s (k + 1)) ^ 2 ≤ s k)
    (hlo : ∀ k, 1 + x / 2 ^ k ≤ s k) :
    Real.exp x ≤ s 0 := by
  have bound (k : ℕ) : s k ^ (2 ^ k : ℕ) ≤ s 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ', pow_mul]
        exact le_trans (pow_le_pow_left₀ (sq_nonneg _) (hsq k) _) ih
  have hlim := (Real.tendsto_one_add_div_pow_exp x).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  refine le_of_tendsto' hlim fun k => ?_
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  exact le_trans (pow_le_pow_left₀ (by positivity) (hlo k) _) (bound k)

/-- Suppose a law of second moment `v` has mgf bounded above by that of
a centered Gaussian, and is the convolution square of a law of half the
second moment; suppose this can be iterated forever, all laws having finite
mgf. Then the law is centered Gaussian. -/
theorem bisection
    (μ : ℕ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)] (v : ℝ)
    (hs : ∀ k, Integrable (fun x : ℝ => x ^ 2) (μ k))
    (h2 : ∀ k, ∫ x : ℝ, x ^ 2 ∂(μ k) = v / 2 ^ k)
    (hi : ∀ k (t : ℝ), Integrable (fun x => Real.exp (t * x)) (μ k))
    (hconv : ∀ k, μ k = μ (k+1) ∗ μ (k+1))
    (hmgf : ∀ t, mgf id (μ 0) t ≤ Real.exp (v * t ^ 2 / 2)) :
    μ 0 = gaussianReal 0 v.toNNReal := by
  have hv : 0 ≤ v := by
    have h : 0 ≤ ∫ x : ℝ, x ^ 2 ∂(μ 0) := integral_nonneg fun x => sq_nonneg x
    simpa [h2] using h
  have eq : mgf id (μ 0) = mgf id (gaussianReal 0 v.toNNReal) := by
    funext t
    simp only [mgf_id_gaussianReal, zero_mul, zero_add, Real.coe_toNNReal _ hv]
    refine (hmgf t).antisymm ?_
    have h := exp_of_bisect (v * t ^ 2 / 2) (by positivity)
      (fun k => (mgf id (μ k) t + mgf id (μ k) (-t)) / 2)
      (by
        intro k
        rw [hconv k, mgf_conv, mgf_conv]
        linarith [sq_nonneg (mgf id (μ (k+1)) t - mgf id (μ (k+1)) (-t))])
      (by
        intro k
        have h := cosh_mgf_bound (μ k) (hs k) (hi k) t
        rw [h2] at h
        rw [show v * t ^ 2 / 2 / 2 ^ k = v / 2 ^ k * t ^ 2 / 2 by ring]
        exact h)
    have h' := hmgf (-t)
    rw [neg_sq] at h'
    linarith
  have full : integrableExpSet id (μ 0) = Set.univ := Set.eq_univ_of_forall (hi 0)
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf eq (by simp [full])

end OAI.NumberTheory.BSD.C02.LA

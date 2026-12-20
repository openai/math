module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Polar
public import OAI.NumberTheory.RankCircuits.Momentum.Tails
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set ProbabilityTheory OAI.NumberTheory.RankCircuits.Momentum
open scoped ENNReal

variable {ι : Type} [Fintype ι]

private theorem vertical :
    ∫⁻ r in Ioi (1:ℝ), ENNReal.ofReal ((r^2)⁻¹) = 1 := by
  have e : (fun r : ℝ => (r^2)⁻¹) = fun r => r ^ (-2 : ℝ) := by
    ext x
    rw [show (-2:ℝ) = ((-2:ℤ):ℝ) by norm_num, Real.rpow_intCast]
    rw [zpow_neg, zpow_ofNat]
  rw [← ofReal_integral_eq_lintegral_ofReal _ (.of_forall fun _ => by positivity),
    e, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  · norm_num
  · rw [e]
    exact integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one

/-- Angular is the slope distribution of momentum restricted to the
vertical tail starting at one. -/
theorem tail_one {g : Slope ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, (if 1 < mom ι p none then g (slope (mom ι p)) else 0) ∂Λ (Space ι) =
      ∫⁻ x, g x ∂angular ι := by
  have t := lambda_mul (f := (Ioi 1).indicator fun _ => 1) (measurable_const.indicator measurableSet_Ioi)
    (fun r hr => indicator_of_notMem (show r ∉ Ioi 1 from not_lt.mpr (hr.trans zero_le_one)) _)
    hg
  have e : (∫⁻ r : ℝ, if 1 < r then ENNReal.ofReal (r ^ 2)⁻¹ else 0) = 1 := by
    simpa [← lintegral_indicator measurableSet_Ioi, indicator] using vertical
  simp [indicator, e] at t
  refine (lintegral_congr fun p => ?_).trans t
  by_cases hp : 1 < p.fst <;> simp [hp]

instance : IsProbabilityMeasure (angular ι) where
  measure_univ := by
    let v := dual ι (coord none)
    have u : ‖v‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
      simp [v, OAI.NumberTheory.RankCircuits.Scene.up]
    have h : ∀ p, inner ℝ v p = mom ι p none :=
      fun p => dual_inner _ p
    have e := Λ_halfspace v zero_lt_one
    simp_rw [h, u, div_one, ENNReal.ofReal_one] at e
    rw [← lintegral_indicator_one (measurableSet_lt measurable_const (by fun_prop))] at e
    have t := tail_one (ι := ι) (g := fun _ => 1) measurable_const
    simp only [lintegral_const, one_mul] at t
    rw [← t]
    refine (lintegral_congr fun p => ?_).trans e
    by_cases hp : 1 < p.fst <;> simp [indicator, hp]

/-- Equivalently: take standard Gaussian, tilt by positive part of
vertical coordinate, normalize, push to slope. -/
theorem tilt {g : Slope ι → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂angular ι =
      ∫⁻ p, ENNReal.ofReal (rootTau * p.fst) * g (slope (mom ι p))
        ∂stdGaussian (Space ι) := by
  rw [← tail_one hg, lambda_blend
    (f := fun p => if 1 < p none then g (slope p) else 0)
    (.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const)
    (by simp)]
  refine lintegral_congr fun p => ?_
  rw [← lintegral_indicator measurableSet_Ioi]
  trans ∫⁻ r : ℝ, (Ioo 0 (rootTau * p.fst)).indicator (fun _ => g (slope (mom ι p))) r
  · refine lintegral_congr fun r => ?_
    by_cases hr : 0 < r
    · have hs : 0 < rootTau / r := div_pos rootTau_pos hr
      simp [indicator, hr, slope_smul _ hs.ne', div_mul_eq_mul_div, lt_div_iff₀ hr]
    · simp [indicator, hr]
  · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const,
      Real.volume_Ioo, sub_zero, mul_comm]

end OAI.NumberTheory.EllipticRank.Wind

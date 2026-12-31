module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Lambda
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Intensity densities in dimensions 1, 2 and 3. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal RealInnerProductSpace Pointwise

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Module
open scoped Real

theorem intensityConst_one : intensityConst 1 = 1 := by norm_num [intensityConst]

theorem intensityConst_two : intensityConst 2 = 1/2 := by
  rw [intensityConst, show ((↑(2 : ℕ) : ℝ) + 1)/2 = 1/2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    show ((↑(2 : ℕ) : ℝ) - 1)/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem intensityConst_three : intensityConst 3 = 1/π := by
  rw [intensityConst, show ((↑(3 : ℕ) : ℝ) + 1)/2 = 1+1 by norm_num,
    Real.Gamma_add_one one_ne_zero]
  norm_num

theorem Λ_real :
    Λ ℝ = volume.withDensity (fun x => ENNReal.ofReal (1 / x^2)) := by
  rw [Λ_eq_withDensity]
  congr 1
  funext z
  rw [ΛDensity, finrank_self, intensityConst_one, Real.norm_eq_abs,
    show 1+1 = 2 from rfl, sq_abs]

theorem Λ_plane :
    Λ Plane = volume.withDensity (fun z => ENNReal.ofReal (1 / (2*‖z‖^3))) := by
  rw [Λ_eq_withDensity]
  congr 1
  funext z
  rw [ΛDensity, Complex.finrank_real_complex, intensityConst_two, div_div]

theorem Λ_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (h : finrank ℝ E = 3) :
    Λ E = volume.withDensity (fun z => ENNReal.ofReal (1 / (π*‖z‖^4))) := by
  rw [Λ_eq_withDensity]
  congr 1
  funext z
  rw [ΛDensity, h, intensityConst_three, div_div]

theorem Λ_Ioi {a : ℝ} (ha : 0 < a) : Λ ℝ (Ioi a) = ENNReal.ofReal (1/a) := by
  have h : (∫ x : ℝ in Ioi a, 1 / x^2) = 1/a := by
    convert! integral_Ioi_rpow_of_lt (a := -2) (by norm_num) ha using 1
    · refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      rw [Real.rpow_neg (ha.trans hx).le, Real.rpow_two, one_div]
    · norm_num [Real.rpow_neg ha.le, one_div]
  have hi : Integrable (fun x : ℝ => 1 / x^2) (volume.restrict (Ioi a)) := by
    by_contra he
    rw [integral_undef he] at h
    exact (one_div_pos.mpr ha).ne h
  rw [Λ_real, withDensity_apply _ measurableSet_Ioi, ← h, ofReal_integral_eq_lintegral_ofReal hi]
  exact Eventually.of_forall (fun x => show 0 ≤ 1 / x^2 from by positivity)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pulse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OAI.Analysis.Langlands.FourierBasic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OAI.Analysis.Langlands.LaplaceConvolution
import OAI.Analysis.Langlands.AngularFourierInversion

/-!
# Fourier transform of a rectangular exponential pulse

P1 scalar:multiplier. We use positive angular frequencies to Fourier transform the pulse;
its squared amplitude is even so insensitive to this convention. For the parameters
of interest (slope and length positive), the squared amplitude is comparable to
`1 / (1 + t^2)`, including strict positivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- Squared Fourier amplitude of the pulse (= Fourier transform of `pulseCorr`). -/
def pulsePower (r u t : ℝ) : ℝ :=
  ‖angFT (fun x => (pulse r u x : ℂ)) t‖ ^ 2

variable (r u : ℝ)


lemma pulsePower_nonneg (t : ℝ) : 0 ≤ pulsePower r u t := sq_nonneg _

@[fun_prop] lemma pulsePower_continuous : Continuous (pulsePower r u) :=
  (continuous_angFT _).norm.pow _

lemma angFT_pulse_neg (t : ℝ) :
    angFT (fun x => (pulse r u x : ℂ)) (-t) =
      conj (angFT (fun x => (pulse r u x : ℂ)) t) := by
  simpa only [conj_ofReal, neg_neg] using angFT_conj (fun x => (pulse r u x : ℂ)) (-t)

lemma pulsePower_neg (t : ℝ) : pulsePower r u (-t) = pulsePower r u t := by
  rw [pulsePower, pulsePower, angFT_pulse_neg, RCLike.norm_conj]

variable {r u} (hr : 0 < r) (hu : 0 < u)
include hr hu

lemma angFT_pulse (t : ℝ) :
    angFT (fun x => (pulse r u x : ℂ)) t =
      (exp ((I * t + r) * u) - 1) / (I * t + r) := by
  have h (x : ℝ) : exp (I * t * x) * pulse r u x =
      (Icc 0 u).indicator (fun x => exp ((I * t + r) * x)) x := by
    by_cases hx : x ∈ Icc 0 u <;> simp [pulse, hx, add_mul, exp_add]
  have hn : I * t + r ≠ 0 := fun he => hr.ne' (by simpa using congrArg re he)
  simp only [angFT_eq_integral, smul_eq_mul, h]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hu.le, integral_exp_mul_complex hn,
    ofReal_zero, mul_zero, exp_zero]


lemma pulsePower_mul (t : ℝ) :
    (r ^ 2 + t ^ 2) * pulsePower r u t = ‖exp ((I * t + r) * u) - 1‖ ^ 2 := by
  have eq : ‖I * t + r‖ ^ 2 = r ^ 2 + t ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp [sq]
  rw [pulsePower, angFT_pulse hr hu, norm_div, div_pow, eq,
    mul_div_cancel₀ _ (by positivity)]

lemma pulsePower_upper :
    ∃ C > 0, ∀ t : ℝ, (1 + t ^ 2) * pulsePower r u t ≤ C := by
  let m := min (r ^ 2) 1
  have hm : 0 < m := lt_min (by positivity) zero_lt_one
  refine ⟨(Real.exp (r * u) + 1) ^ 2 / m, by positivity, fun t => (le_div_iff₀' hm).mpr ?_⟩
  rw [← mul_assoc]
  calc
    _ ≤ (r ^ 2 + t ^ 2) * pulsePower r u t := by
      apply mul_le_mul_of_nonneg_right _ (pulsePower_nonneg ..)
      rw [mul_add, mul_one]
      exact add_le_add (min_le_left ..)
        (mul_le_of_le_one_left (sq_nonneg _) (min_le_right ..))
    _ ≤ _ := by
      rw [pulsePower_mul hr hu]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa [norm_exp] using norm_sub_le (exp ((I * t + r) * u)) 1

lemma pulsePower_lower :
    ∃ c > 0, ∀ t : ℝ, c ≤ (1 + t ^ 2) * pulsePower r u t := by

  let M := max (r ^ 2) 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  have he : 0 < Real.exp (r * u) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hr hu))
  refine ⟨(Real.exp (r * u) - 1) ^ 2 / M, by positivity, fun t => (div_le_iff₀' hM).mpr ?_⟩
  rw [← mul_assoc]
  calc
    _ ≤ (r ^ 2 + t ^ 2) * pulsePower r u t := by
      rw [pulsePower_mul hr hu]
      apply pow_le_pow_left₀ he.le
      simpa [norm_exp] using norm_sub_norm_le (exp ((I * t + r) * u)) 1
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pulsePower_nonneg ..)
      rw [mul_add, mul_one]
      exact add_le_add (le_max_left ..)
        (le_mul_of_one_le_left (sq_nonneg _) (le_max_right ..))

lemma pulsePower_pos (t : ℝ) : 0 < pulsePower r u t := by
  obtain ⟨_, hc, h⟩ := pulsePower_lower hr hu
  exact pos_of_mul_pos_right (hc.trans_le (h t)) (by positivity)


/-- Difference-operator identity used to unsmooth the signed measure. -/
lemma pulsePower_difference (t : ℝ) :
    (r ^ 2 + (t : ℂ) ^ 2) * pulsePower r u t =
      1 + (Real.exp (r * u) : ℂ) ^ 2 -
        Real.exp (r * u) * (exp (I * t * u) + exp (- (I * t * u))) := by
  have h := congrArg ofReal (pulsePower_mul hr hu t)
  rw [ofReal_mul, ofReal_add, ofReal_pow, ofReal_pow,
    ← normSq_eq_norm_sq, ← mul_conj] at h
  rw [h, ofReal_exp, ofReal_mul, add_mul, exp_add]
  simp only [map_sub, map_mul, map_one, ← exp_conj, conj_ofReal, conj_I, neg_mul]
  have he : exp (I * t * u) * exp (- (I * t * u)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination (exp (r * u)) ^ 2 * he


omit hr hu
variable (r u)

open Convolution in
lemma angFT_pulseCorr (t : ℝ) :
    angFT (fun s => (pulseCorr r u s : ℂ)) t = pulsePower r u t := by
  let f (x : ℝ) := (pulse r u x : ℂ)
  have hf : Integrable f := (pulse_integrable ..).ofReal
  have h : (fun s => (pulseCorr r u s : ℂ)) =
      (f ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => f (-x))) := by
    funext s
    rw [← pulseCorr_neg, pulseCorr, ← integral_complex_ofReal, convolution_def]
    simp only [ofReal_mul, neg_sub, ← sub_eq_add_neg]
    rfl
  rw [h, angFT_mul_convolution hf hf.comp_neg, angFT_comp_neg, angFT_pulse_neg,
    mul_conj, normSq_eq_norm_sq]
  rfl

lemma integral_pulseCorr :
    (∫ s, pulseCorr r u s) = pulsePower r u 0 := by
  have h := angFT_pulseCorr r u 0
  rw [angFT_zero, integral_complex_ofReal] at h
  exact ofReal_injective h

end OAI.NumberTheory.Langlands.ArithmeticIntersections

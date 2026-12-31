module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.CharMoment
import OAI.NumberTheory.Langlands.PoleCoeff
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.FullLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ResidualInversion
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeWave
import OAI.NumberTheory.Langlands.BetaTest
import OAI.NumberTheory.Langlands.InvertsTest

/-!
# Positive-time formula for a mode
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Complex
open scoped ComplexConjugate ContDiff Real

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G} {w : Kernel ℝ G} {f : ℝ → ℂ}

lemma integrable_mul_charMoment {ν : Measure ℝ}
    (hi : Integrable f ν) (w : Kernel ℝ G) [IsMarkovKernel w] (ρ : UDual G) :
    Integrable (fun x ↦ f x * charMoment (w x) ρ) ν :=
  hi.mono (hi.1.mul (measurable_charMoment _ _).aestronglyMeasurable)
    (Eventually.of_forall fun _ ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_charMoment_le _ _))

lemma integrable_mul_conj_charMoment {ν : Measure ℝ}
    (hi : Integrable f ν) (w : Kernel ℝ G) [IsMarkovKernel w] (ρ : UDual G) :
    Integrable (fun x ↦ f x * conj (charMoment (w x) ρ)) ν := by
  have hm := measurable_charMoment w ρ
  exact hi.mono (hi.1.mul (by apply Measurable.aestronglyMeasurable; fun_prop)) (Eventually.of_forall fun x ↦ by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charMoment_le _ _))

lemma integral_primeMeasure_indicator {f : ℝ → ℂ} (hi : Integrable f (primeMeasure S)) :
    ∫ x, f x ∂primeMeasure S =
      ∑' m, {m : Nat.Primes × ℕ+ | m.1 ∈ S}.indicator
        (fun m ↦ primeWeight m • f (primeTime m)) m :=
  (integral_primeMeasure hi).trans (tsum_subtype _ (fun m ↦ primeWeight m • f (primeTime m)))

lemma HasFullLaw.timeKernel_eq (hw : HasFullLaw S h w) (ρ : UDual G)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    timeKernel S (poleCoeff ρ) (traceCoeff h ρ) f = poleCoeff ρ * pole f -
      ∫ x, f x * charMoment (w x) ρ + f (-x) * conj (charMoment (w x) ρ)
        ∂primeMeasure Sᶜ := by
  classical
  have := hw.prob
  have hn : Integrable (fun x ↦ f (-x)) (primeMeasure Sᶜ) :=
    (hf.comp' continuous_neg).integrable_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.neg ℝ))
  rw [timeKernel, integral_primeMeasure_indicator (f := fun x ↦ f x * charMoment (w x) ρ +
    f (-x) * conj (charMoment (w x) ρ)) ((integrable_mul_charMoment
    (hf.integrable_of_hasCompactSupport hc) w ρ).add
    (integrable_mul_conj_charMoment hn w ρ))]
  congr 1
  apply tsum_congr
  intro m
  by_cases hm : m.1 ∈ S
  · rw [ite_eq_left hm, indicator_of_notMem (show m ∉ {m : Nat.Primes × ℕ+ | m.1 ∈ Sᶜ} from not_not.mpr hm)]
  rw [ite_eq_right hm, indicator_of_mem (show m ∈ {m : Nat.Primes × ℕ+ | m.1 ∈ Sᶜ} from hm), hw.atPrime m hm,
    Complex.real_smul, traceCoeff]
  ring

lemma IsSpectrum.modeWave_formula (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
    (ρ : UDual G)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    modeWave S h ρ f = ρ.dim *
      ((∫ x, f x * charMoment (w x) ρ + f (-x) * conj (charMoment (w x) ρ)
        ∂primeMeasure Sᶜ) +
      (∫ x, (f x - f 0) * charMoment (w x) ρ ∂betaMeasure S) +
      (∫ x, (f (-x) - f 0) * conj (charMoment (w x) ρ) ∂betaMeasure S) -
      modeResidual S h ρ 0 * f 0) := by
  have e := (hs.pair ρ).represents f hf hc
  rw [hw.timeKernel_eq ρ hf.continuous hc,
    (hw.toHasResidualLaw.inversion hs.sparse ρ (inverts_test hf hc)).2] at e
  rw [modeWave, sub_eq_iff_eq_add.mp e]
  have hp : (poleCoeff ρ : ℂ) * ρ.dim = poleCoeff ρ := by exact_mod_cast poleCoeff_mul_dim ρ
  field_simp
  linear_combination -(pole f) * hp

/-- P1 wave:nonzero. -/
lemma IsSpectrum.modeWave_of_zero (hs : IsSpectrum S h) (hw : HasFullLaw S h w)
    (ρ : UDual G)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hz : f 0 = 0) :
    modeWave S h ρ f = ρ.dim *
      ∫ x, f x * charMoment (w x) ρ + f (-x) * conj (charMoment (w x) ρ)
        ∂betaMeasure univ := by
  have := hw.prob
  have h1 := integrable_mul_charMoment (integrable_betaMeasure_of_test univ hf hc hz) w ρ
  have h2 := integrable_mul_conj_charMoment
    (integrable_betaMeasure_of_test (f := fun x ↦ f (-x)) univ
      (by fun_prop) (hc.comp_homeomorph (Homeomorph.neg ℝ)) (by simpa)) w ρ
  rw [← betaMeasure_add_prime_compl S, integrable_add_measure] at h1 h2
  rw [hs.modeWave_formula hw ρ hf hc, hz]
  simp only [sub_zero, mul_zero]
  rw [← betaMeasure_add_prime_compl S, integral_add_measure, integral_add h1.1 h2.1]
  · ring
  · exact h1.1.add h2.1
  · exact h1.2.add h2.2

end OAI.NumberTheory.Langlands.ArithmeticIntersections

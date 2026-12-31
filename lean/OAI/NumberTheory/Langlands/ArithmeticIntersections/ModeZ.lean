module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RepZDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Spectrum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeWave
public import OAI.NumberTheory.Langlands.FrequencyBound.Frequency
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraKernel

/-!
# Mode frequency measures
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Analysis.Langlands

open _root_.MeasureTheory
open scoped Real

lemma pole_eq_laplace {f : ℝ → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) :
    pole f = laplace f (1 / 2) + laplace f (-1 / 2) := by
  simpa only [neg_div] using pole_laplace hf hc

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {S : Set Nat.Primes} {h : Nat.Primes → Measure G}

lemma modeWave_eq (S : Set Nat.Primes) (h : Nat.Primes → Measure G) (ρ : UDual G)
    (f : ℝ → ℂ) :
    modeWave S h ρ f = poleCoeff ρ * pole f - ∫ t, angFT f t ∂modeZ S h ρ := by
  rw [modeWave, modeZ, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul]
  push_cast
  rfl

lemma IsSpectrum.modeZ_lower (hs : IsSpectrum S h) (ρ : UDual G)
    {t} (ht : t ∈ (modeMeasure S h ρ).support) : 1 ≤ modeZ S h ρ {t} := by
  have h1 : 1 ≤ (modeZ S h ρ {t}).toReal := by
    rw [modeZ, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), one_mul]
    exact hs.mass _ _ ht
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_toReal_le

lemma IsSpectrum.modeZ_bound (hs : IsSpectrum S h) (ρ : UDual G) :
    FrequencyBound (modeZ S h ρ) where
  growth := by
    obtain ⟨C, hC, hb⟩ := (hs.pair ρ).growth
    refine ⟨ρ.dim / (2 * π) * C, by positivity, fun t => ?_⟩
    rw [modeZ, Measure.smul_apply, smul_eq_mul, mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (hb t) _
  lower t ht := by
    have ht' : t ∈ (modeMeasure S h ρ).support := by
      rw [Measure.mem_support_iff] at ht ⊢
      refine ht.mono fun u hu => ?_
      contrapose! hu
      rw [modeZ, Measure.smul_apply, nonpos_iff_eq_zero.mp hu, smul_zero]
    exact hs.modeZ_lower _ ht'

lemma IsSpectrum.modeZ_ne_zero (hs : IsSpectrum S h) (ρ : UDual G) :
    modeZ S h ρ ≠ 0 := by
  obtain ⟨t, ht⟩ := Measure.nonempty_support (hs.ne_zero ρ)
  intro h0
  simpa [h0] using hs.modeZ_lower _ ht

end OAI.NumberTheory.Langlands.ArithmeticIntersections

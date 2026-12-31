module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeAlgebra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ModeZ
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
import OAI.NumberTheory.Langlands.FrequencyBound.FrequencyBasic
import OAI.NumberTheory.Langlands.MeasureExt

/-!
# Pure point spectral formula for a mode
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex
open scoped ContDiff

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

def modePolar (ρ : UDual G) : Multiset (ℂ × ℂ) :=
  (1/2, poleCoeff ρ) ::ₘ (-1/2, poleCoeff ρ) ::ₘ 0

namespace IsSpectrum

open Analysis.Langlands

variable {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
  (hs : IsSpectrum S h) (ρ : UDual G) {f g : ℝ → ℂ}
include hs

lemma integrable_angFT (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (angFT f) (modeMeasure S h ρ) :=
  haveI := (hs.pair ρ).growth.hasTemperateGrowth_log
  integrable_angFT_of_hasCompactSupport hf hc

lemma modeWave_add (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    modeWave S h ρ (fun x ↦ f x + g x) = modeWave S h ρ f + modeWave S h ρ g :=
  modeWave_add_of_integrable hf.continuous hfc hg.continuous hgc
    (hs.integrable_angFT ρ hf hfc) (hs.integrable_angFT ρ hg hgc)

lemma modeWave_expansion (hf : Continuous f) (hc : HasCompactSupport f)
    (hi : Integrable (angFT f) (modeZ S h ρ)) :
    modeWave S h ρ f = Explicit.polarTerm (modePolar ρ) f +
      ∑' t, -((modeZ S h ρ).real {t} : ℂ) * angFT f t := by
  rw [modeWave_eq, (hs.modeZ_bound ρ).integral_eq_tsum hi, pole_eq_laplace hf hc]
  simp [modePolar, Explicit.polarTerm, Complex.real_smul, mul_add, sub_eq_add_neg, tsum_neg]

lemma modeWave_isSpectral : Explicit.IsSpectral (modeWave S h ρ) where
  hermitian f _ _ := by rw [modeWave_conj_neg, starRingEnd_self_apply]
  expansion := by
    refine ⟨modePolar ρ, fun t ↦ -((modeZ S h ρ).real {t} : ℂ), ⟨2, ?_⟩,
      fun f hf hc ↦ hs.modeWave_expansion ρ hf.continuous hc
        ((hs.modeZ_bound ρ).integrable_angFT hf hc)⟩
    simpa [abs_of_nonneg measureReal_nonneg] using (hs.modeZ_bound ρ).summable_weight

end IsSpectrum
end OAI.NumberTheory.Langlands.ArithmeticIntersections

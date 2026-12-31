module

public import OAI.Analysis.Langlands.AngularFourierInversion
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Almost everywhere Fourier inversion and uniqueness on L¹
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open Filter
open scoped FourierTransform SchwartzMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

variable [CompleteSpace E]

lemma integral_fourier_smul {f : V → ℂ} {g : V → E}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕 f x • g x = ∫ x, f x • 𝓕 g x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ V) Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf hg

lemma integral_fourierInv_smul {f : V → ℂ} {g : V → E}
    (hf : Integrable f) (hg : Integrable g) :
    ∫ x, 𝓕⁻ f x • g x = ∫ x, f x • 𝓕⁻ g x := by
  rw [Real.fourierInv_eq_fourier_comp_neg,
    integral_fourier_smul _ hg, ← integral_neg_eq_self]
  · simp only [neg_neg, Real.fourierInv_eq_fourier_neg]
  · exact hf.comp_neg

private lemma ae_eq_of_schwartz {f g : V → E} (hf : LocallyIntegrable f)
    (hg : LocallyIntegrable g)
    (h : ∀ φ : 𝓢(V, ℂ), ∫ x, φ x • f x = ∫ x, φ x • g x) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg (fun φ hφ hφ' ↦ ?_)
  have hc : HasCompactSupport (ofRealCLM ∘ φ) := hφ'.comp_left (map_zero _)
  simpa using h (hc.toSchwartzMap (ofRealCLM.contDiff.comp hφ))

variable {f g : V → E}

/-- Uniqueness of integrable functions by Fourier transform. -/
lemma ae_eq_of_fourier_eq (hf : Integrable f) (hg : Integrable g) (he : 𝓕 f = 𝓕 g) :
    f =ᵐ[volume] g := by
  refine ae_eq_of_schwartz hf.locallyIntegrable hg.locallyIntegrable fun φ ↦ ?_
  have hφ : ⇑φ = 𝓕 ⇑(𝓕⁻ φ : 𝓢(V, ℂ)) := by rw [← SchwartzMap.fourier_coe]; simp
  rw [hφ, integral_fourier_smul (𝓕⁻ φ).integrable hf,
    integral_fourier_smul (𝓕⁻ φ).integrable hg, he]

lemma fourierInv_fourier_ae (hf : Integrable f) (h' : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) =ᵐ[volume] f := by
  have hc : Continuous (𝓕⁻ (𝓕 f)) := by
    rw [Real.fourierInv_eq_fourier_comp_neg]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h'.comp_neg
  refine ae_eq_of_schwartz hc.locallyIntegrable hf.locallyIntegrable fun φ ↦ ?_
  rw [← integral_fourierInv_smul φ.integrable h', ← SchwartzMap.fourierInv_coe,
    ← integral_fourier_smul (𝓕⁻ φ).integrable hf, ← SchwartzMap.fourier_coe]
  simp

section line
variable {f g : ℝ → E}

lemma ae_eq_of_angFT_eq (hf : Integrable f) (hg : Integrable g) (he : angFT f = angFT g) :
    f =ᵐ[volume] g :=
  ae_eq_of_fourier_eq hf hg (by ext; rw [fourier_eq_angFT, fourier_eq_angFT, he])

lemma angFT_inversion_ae (hf : Integrable f) (h' : Integrable (angFT f)) :
    ∀ᵐ x, angFT (angFT f) (-x) = (2 * π) • f x := by
  filter_upwards [fourierInv_fourier_ae hf (integrable_fourier_iff.mpr h')] with x hx
  rw [angFT_angFT_eq, neg_neg, hx]

/-- Laplace uniqueness from values on a vertical line. -/
lemma ae_eq_of_laplace_eq {z : ℂ} (hf : LaplaceIntegrable f z) (hg : LaplaceIntegrable g z)
    (he : ∀ t : ℝ, laplace f (z + I * t) = laplace g (z + I * t)) :
    f =ᵐ[volume] g := by
  refine (ae_eq_of_angFT_eq hf.integrable hg.integrable (funext fun t ↦ ?_)).mono
    (fun x hx ↦ smul_right_injective E (exp_ne_zero _) hx)
  rw [angFT, angFT, laplace_exp_smul, laplace_exp_smul, add_comm, he]

end line

end OAI.Analysis.Langlands

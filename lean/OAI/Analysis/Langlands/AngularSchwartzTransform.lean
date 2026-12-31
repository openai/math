module

public import OAI.Analysis.Langlands.AngularFourierInversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Angular Fourier transforms on Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped SchwartzMap FourierTransform

/-- Precompose by a nonzero dilation. -/
def schwartzDilate {a : ℝ} (ha : a ≠ 0) : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ ℝ)

@[simp] lemma schwartzDilate_apply {a : ℝ} (ha : a ≠ 0) (f : 𝓢(ℝ, E)) (x : ℝ) :
    schwartzDilate ha f x = f (a * x) := rfl

/-- Precompose by negation. -/
def schwartzReflect : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)

@[simp] lemma schwartzReflect_apply (f : 𝓢(ℝ, E)) (x : ℝ) :
    schwartzReflect f x = f (-x) := rfl

/-- Positive angular Fourier transform on Schwartz space. -/
def angFTCLM : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E) := by
  let L : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E) :=
    (schwartzDilate (a := (-(2 * π))⁻¹) (inv_ne_zero (neg_ne_zero.mpr (by positivity)))).comp
      (SchwartzMap.fourierTransformCLM ℂ)
  have h (f : 𝓢(ℝ, E)) : angFT f = ⇑(L f) := funext (angFT_eq_fourier f)
  refine L.copy (fun f ↦ ⟨angFT f, ?_, ?_⟩) ?_
  · rw [h]; exact (L f).smooth'
  · rw [h]; exact (L f).decay'
  · ext f t
    exact congrFun (h f) t

/-- Negative angular Fourier transform on Schwartz space (unnormalized). -/
def negFTCLM : 𝓢(ℝ, E) →L[ℂ] 𝓢(ℝ, E) :=
  schwartzReflect.comp angFTCLM

@[simp] lemma coe_angFTCLM (f : 𝓢(ℝ, E)) :
    ⇑(angFTCLM f) = angFT f := rfl

lemma angFTCLM_apply (f : 𝓢(ℝ, E)) (t : ℝ) :
    angFTCLM f t = angFT f t := rfl

@[simp] lemma negFTCLM_apply (f : 𝓢(ℝ, E)) (t : ℝ) :
    negFTCLM f t = angFT f (-t) := rfl

lemma integrable_angFT_schwartz (f : 𝓢(ℝ, E)) :
    Integrable (angFT f) := (angFTCLM f).integrable

variable [CompleteSpace E]

lemma negFTCLM_angFTCLM (f : 𝓢(ℝ, E)) :
    negFTCLM (angFTCLM f) = (2 * π) • f := by
  ext x
  exact angFT_inversion f.integrable (integrable_angFT_schwartz f) f.continuous.continuousAt

lemma angFTCLM_negFTCLM (f : 𝓢(ℝ, E)) :
    angFTCLM (negFTCLM f) = (2 * π) • f := by
  rw [← negFTCLM_angFTCLM]
  ext t
  exact angFT_comp_neg (angFT f) t

/-- Positive angular Fourier transform is an automorphism of Schwartz space. -/
def angFTEquiv : 𝓢(ℝ, E) ≃L[ℂ] 𝓢(ℝ, E) :=
  ContinuousLinearEquiv.equivOfInverse angFTCLM ((2 * π)⁻¹ • negFTCLM)
    (fun f ↦ by
      rw [smul_apply, negFTCLM_angFTCLM, inv_smul_smul₀ (by positivity)])
    (fun f ↦ by
      rw [smul_apply, ContinuousLinearMap.map_smul_of_tower, angFTCLM_negFTCLM,
        inv_smul_smul₀ (by positivity)])

lemma angFTEquiv_apply (f : 𝓢(ℝ, E)) :
    angFTEquiv f = angFTCLM f := rfl

lemma angFTEquiv_symm_apply (f : 𝓢(ℝ, E)) :
    angFTEquiv.symm f = (2 * π)⁻¹ • negFTCLM f := rfl

/-- Negative angular Fourier transform is an automorphism of Schwartz space. -/
def negFTEquiv : 𝓢(ℝ, E) ≃L[ℂ] 𝓢(ℝ, E) :=
  ContinuousLinearEquiv.equivOfInverse negFTCLM ((2 * π)⁻¹ • angFTCLM)
    (fun f ↦ by
      rw [smul_apply, angFTCLM_negFTCLM, inv_smul_smul₀ (by positivity)])
    (fun f ↦ by
      rw [smul_apply, ContinuousLinearMap.map_smul_of_tower, negFTCLM_angFTCLM,
        inv_smul_smul₀ (by positivity)])

lemma negFTEquiv_apply (f : 𝓢(ℝ, E)) :
    negFTEquiv f = negFTCLM f := rfl

lemma negFTEquiv_symm_apply (f : 𝓢(ℝ, E)) :
    negFTEquiv.symm f = (2 * π)⁻¹ • angFTCLM f := rfl

end OAI.Analysis.Langlands

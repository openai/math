module

public import OAI.Analysis.Langlands.PairInversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Paired Fourier transform in Schwartz space
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace FourierTransform NNReal

namespace OAI.Analysis.Langlands

variable {E F V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {μ : Measure E}

open scoped SchwartzMap

section
variable [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair] (μ : Measure E) [μ.IsAddHaarMeasure]

lemma pairFT_exists_clm :
    ∃ L : 𝓢(E, V) →L[ℂ] 𝓢(F, V), ∀ f : 𝓢(E, V), pairFT B μ f = ⇑(L f) := by
  let H := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  obtain ⟨e⟩ : Nonempty (E ≃L[ℝ] H) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [H])
  obtain ⟨d, h⟩ := exists_dual_coords B e
  obtain ⟨a, -, hμ⟩ := exists_map_eq_smul_volume e μ
  let T : 𝓢(E, V) →L[ℂ] 𝓢(H, V) :=
    (SchwartzMap.fourierTransformCLM ℂ).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm)
  let d' := d.trans (ContinuousLinearEquiv.neg ℝ)
  refine ⟨(a : ℝ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ d').comp T,
    fun f ↦ funext fun y ↦ ?_⟩
  rw [pairFT_eq_fourierInv h hμ, Real.fourierInv_eq_fourier_neg]
  rfl

/-- Paired Fourier transform on Schwartz space. -/
def pairFTCLM : 𝓢(E, V) →L[ℂ] 𝓢(F, V) := by
  let L := (pairFT_exists_clm (V := V) B μ).choose
  have h (f : 𝓢(E, V)) : pairFT B μ f = ⇑(L f) :=
    (pairFT_exists_clm B μ).choose_spec f
  refine L.copy (fun f ↦ ⟨pairFT B μ f, ?_, ?_⟩) ?_
  · rw [h]; exact (L f).smooth'
  · rw [h]; exact (L f).decay'
  · ext f y
    exact congrFun (h f) y

lemma coe_pairFTCLM (f : 𝓢(E, V)) : ⇑(pairFTCLM B μ f) = pairFT B μ f := rfl

lemma pairFTCLM_apply (f : 𝓢(E, V)) (y : F) : pairFTCLM B μ f y = pairFT B μ f y := rfl

end

section
variable [MeasurableSpace F] [BorelSpace E] [BorelSpace F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {ν : Measure F} [B.IsPerfPair] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
  [CompleteSpace V] {c : ℝ}

lemma PairNormalization.inversion_schwartz (h : PairNormalization B μ ν c)
    (f : 𝓢(E, V)) (x : E) :
    pairFT B.flip ν (pairFT B μ f) x = c • f (-x) :=
  h.inversion' f.integrable (pairFTCLM B μ f).integrable f.continuous x

lemma pairNormalization_of_schwartz (f : 𝓢(E, V)) (x : E) (hx : f x ≠ 0)
    (he : pairFT B.flip ν (pairFT B μ f) (-x) = c • f x) :
    PairNormalization B μ ν c :=
  pairNormalization_of_test f.integrable (pairFTCLM B μ f).integrable
    f.continuous.continuousAt hx he

end

lemma pairFTCLM_isHomeomorph [BorelSpace E] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [CompleteSpace V]
    (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair] (μ : Measure E) [μ.IsAddHaarMeasure] :
    IsHomeomorph (pairFTCLM (V := V) B μ) := by
  borelize F
  let ν : Measure F := Measure.addHaar
  obtain ⟨c, h⟩ := exists_pairNormalization B μ ν
  let T := pairFTCLM (V := V) B μ
  let S := pairFTCLM (V := V) B.flip ν
  let U := c⁻¹ •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)).comp S
  have hl : Function.LeftInverse U T := by
    intro f
    ext x
    change c⁻¹ • pairFT B.flip ν (pairFT B μ f) (-x) = _
    rw [h.inversion_schwartz, neg_neg, inv_smul_smul₀ h.pos.ne']
  have hs : Function.Surjective T := by
    intro g
    let g' := c⁻¹ •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) g
    refine ⟨S g', ?_⟩
    ext y
    refine (h.flip.inversion_schwartz g' y).trans ?_
    change c • (c⁻¹ • g (- -y)) = _
    rw [neg_neg, smul_inv_smul₀ h.pos.ne']
  exact (ContinuousLinearEquiv.equivOfInverse T U hl
    (hl.rightInverse_of_surjective hs)).toHomeomorph.isHomeomorph

end OAI.Analysis.Langlands

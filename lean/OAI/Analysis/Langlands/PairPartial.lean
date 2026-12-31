module

public import OAI.Analysis.Langlands.PairSchwartz
public import OAI.Analysis.Langlands.SchwartzSliceOp

/-!
# Partial Fourier transform in Schwartz space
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

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [BorelSpace E] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [FiniteDimensional ℝ X] [CompleteSpace V]

section
variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) [B.IsPerfPair] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Fourier transform in the second variable, for a perfect pairing,
as a continuous linear map on Schwartz space. -/
def partialFTCLM : 𝓢(X × E, V) →L[ℂ] 𝓢(X × F, V) :=
  sliceOp (pairFTCLM B μ)

lemma coe_partialFTCLM (f : 𝓢(X × E, V)) :
    ⇑(partialFTCLM B μ f) = partialFT B μ f := rfl

lemma partialFTCLM_apply (f : 𝓢(X × E, V)) (z : X × F) :
    partialFTCLM B μ f z = partialFT B μ f z := rfl

end

omit [FiniteDimensional ℝ X] in
lemma PairNormalization.inversion_partial [MeasurableSpace F] [BorelSpace F]
    [B.IsPerfPair] [μ.IsAddHaarMeasure] {ν : Measure F} [ν.IsAddHaarMeasure] {c : ℝ}
    (h : PairNormalization B μ ν c) (f : 𝓢(X × E, V)) (x : X) (y : E) :
    partialFT B.flip ν (partialFT B μ f) (x, y) = c • f (x, -y) :=
  h.inversion_schwartz (slice f x) y

end OAI.Analysis.Langlands

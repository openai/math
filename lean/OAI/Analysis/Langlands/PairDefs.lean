module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Positive Fourier transform for a real pairing
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace OAI.Analysis.Langlands

variable {E F V X : Type*}
  [AddCommGroup E] [Module ℝ E] [MeasurableSpace E]
  [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
  (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (μ : Measure E)

/-- Fourier transform for a real pairing. Positive sign in the exponential,
frequency measured in cycles. -/
def pairFT (f : E → V) (y : F) : V :=
  ∫ x, Real.fourierChar (B x y) • f x ∂μ

/-- Fourier transform in the second variable. -/
def partialFT (f : X × E → V) (z : X × F) : V :=
  pairFT B μ (fun x ↦ f (z.1, x)) z.2

end OAI.Analysis.Langlands

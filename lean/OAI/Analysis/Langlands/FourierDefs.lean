module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transform conventions on the real line

Many manuscripts Fourier transform a time profile with **positive** angular
frequency, then transform a spectral test with negative sign. Use `angFT f t`
resp. `angFT h (-x)`, neither including any normalization factor. As with
Mathlib's transforms, these definitions use the Bochner integral and return
zero when not integrable (or when the target space is incomplete).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Complex MeasureTheory
open scoped Real

namespace OAI.Analysis.Langlands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Bilateral Laplace transform with positive sign. -/
def laplace (f : ℝ → E) (z : ℂ) : E :=
  ∫ x : ℝ, exp (z * x) • f x

/-- Integrability of the integrand defining `laplace`. -/
def LaplaceIntegrable (f : ℝ → E) (z : ℂ) : Prop :=
  Integrable (fun x : ℝ ↦ exp (z * x) • f x)

/-- Positive angular Fourier transform. -/
def angFT (f : ℝ → E) (t : ℝ) : E :=
  laplace f (I * t)

end OAI.Analysis.Langlands

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Data.Nat.Log

/-!
# Raw regularization filter

Actual real implementation. At any bandwidth we can afford derivative
costs larger by log powers. This filter takes Richardson extrapolation in
dilation of an ordinary smoothing kernel, killing moments through arbitrarily
high fixed orders. Thus in transfer its error can be truly flat, while an
elementary supremum bound on its input yields bounds at every derivative of
the output.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace RawFilter

variable (ι : Type) [Fintype ι]

/-- Radial smooth bump. -/
def bell (u : ι → ℝ) : ℝ :=
  expNegInvGlue (1 - ∑ i, u i ^ 2)

/-- Normalized kernel. -/
def kernel (u : ι → ℝ) : ℝ :=
  (∫ v, bell ι v)⁻¹ * bell ι u

/-- Available logarithmic loss. -/
def slack (T : ℝ) : ℝ :=
  1 + Real.log (1 + max T 0)

/-- Number of vanishing moments. -/
def depth (T : ℝ) : ℕ :=
  Nat.log 2 ⌊slack T⌋₊

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

/-- Richardson extrapolation at dyadic arguments (step `t`).
Each recursion raises the polynomial reproduction order by one. -/
def rich : ℕ → (ℝ → S) → ℝ → S
  | 0, f, t => f t
  | n+1, f, t =>
    let z := rich n f (t/2)
    z + ((2 : ℝ)^(n+1) - 1)⁻¹ • (z - rich n f t)

end RawFilter

variable {ι S : Type} [Fintype ι] [NormedAddCommGroup S] [NormedSpace ℝ S]
open RawFilter

/-- Regularization of a continuous function. Use `T` positive large and `σ`
positive kernel widths. -/
def filterRaw (T : ℝ) (σ : ι → ℝ) (g : (ι → ℝ) → S) (x : ι → ℝ) : S :=
  rich (depth T) (fun t => ∫ u, kernel ι u • g (x + t • (σ * u))) 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc

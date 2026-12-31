module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Archimedean distribution of the explicit formula

Positive half including the subtraction at 1, matching P3 §4.1 equation (eq:arch).
The alternative subtraction at 1/2 + μ gives P1 §27 U (we show agreement for
`-1/2 < μ.re`, as in P1).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Complex MeasureTheory

/-- `g = Γℝ' / Γℝ` (convention: 0 if Γℝ vanishes or isn't differentiable). -/
def digammaℝ : ℂ → ℂ := logDeriv Gammaℝ

/-- Integrand of the archimedean distribution. -/
def archIntegrand (μ : ℂ) (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (exp (-(1/2 + μ)*x) * h x - exp (-x : ℂ) * h 0) / (1 - exp (-2*x))

/-- Positive-half archimedean distribution (`B_μ` P3), on tests such as
compactly supported Lipschitz functions. -/
def archDist (μ : ℂ) (h : ℝ → ℂ) : ℂ :=
  -digammaℝ 1 * h 0 + ∫ x in Ioi (0 : ℝ), archIntegrand μ h x

end OAI.NumberTheory.Langlands

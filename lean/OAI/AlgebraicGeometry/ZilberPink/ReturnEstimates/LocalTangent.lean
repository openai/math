module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin

/-!
# Local parameterizations and tangent spaces
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Topology Filter

namespace Root

variable {ι : Type} [Fintype ι]
variable (r : Root ι)

/-- The parameter coordinates. -/
def param (x : ι → ℂ) : r.σ → ℂ := x ∘ r.idx

/-- Analytic section germ in the parameter coordinates. -/
structure Stem (x : ι → ℂ) (g : (r.σ → ℂ) → (ι → ℂ)) : Prop where
  analytic : AnalyticAt ℂ g (r.param x)
  center : g (r.param x) = x
  mem : ∀ᶠ t in 𝓝 (r.param x), g t ∈ r.base
  right : ∀ᶠ t in 𝓝 (r.param x), r.param (g t) = t

/-- Kernel of raw-equations Jacobian, modeling tangent on the good base. -/
def tan (x : ι → ℂ) : Submodule ℂ (ι → ℂ) :=
  ⨅ i, LinearMap.ker (fderiv ℂ (fun y => MvPolynomial.aeval y (r.raw i)) x).toLinearMap

end Root
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Independence
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Functional-equation hypothesis for sharp products and windows

Centered coordinates. Here we allow **any** positive real level N.
The normalization makes the completed function
`Λ(z) = ((√N/(2π)^d)^z Γ(1+z)^d) L_A(1+z)` on `Re z > 1/2`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar

open Abelian Filter
open scoped Topology

variable {K : Type} [Field K] [NumberField K]

/-- Number of Γ factors (here ordinary gamma, not Γ_ℝ). -/
def gammaDegree (A : Points K) : ℕ :=
  Module.finrank ℚ K * A.dim

def gammaFactor (N : ℝ) (d : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt N / (2 * Real.pi)^d : ℝ) : ℂ) ^ z * Complex.Gamma (1 + z)^d

/-- Standard completion (meromorphic with functional equation).
For an abelian variety, at a real level `N > 0`.

Agreement with the Euler product on the initial domain of
absolute convergence is literal. No requirement on values at
exceptional points elsewhere (`Meromorphic` has the punctured
convention; we also ask for the functional equation only as
meromorphic functions via punctured germs). No growth assumptions. -/
structure Completion (A : Points K) (N : ℝ) (Λ : ℂ → ℂ) : Prop where
  pos : 0 < N
  meromorphic : Meromorphic Λ
  match_L (z : ℂ) : 1/2 < z.re → Λ z = gammaFactor N (gammaDegree A) z * A.euler.L (1 + z)
  reflection : ∃ ε : ℂ, ∀ z, Λ =ᶠ[𝓝[≠] z] (fun w => ε * Λ (-w))

def HasLevel (A : Points K) (N : ℝ) : Prop :=
  ∃ Λ, Completion A N Λ

def Reflects (A : Points K) : Prop :=
  ∃ N, HasLevel A N

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Sonar

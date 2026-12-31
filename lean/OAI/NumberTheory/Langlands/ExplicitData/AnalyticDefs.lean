module

public import OAI.NumberTheory.Langlands.ExplicitData.ExplicitDefs
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Analytic condition for explicit data

This formulation only talks about a prospective logarithmic derivative, not a
completed L-function. Thus no order bounds are needed. It applies in particular
to the situation of P1 §27 (meromorphic completion with functional equation).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ExplicitData

open Complex Filter
open scoped ComplexConjugate

variable (D : ExplicitData)

/-- Prime series term at centered variable `z` (so `s = 1/2+z`). -/
def primeExp (z : ℂ) : Nat.Primes × ℕ+ → ℂ :=
  D.primeTerm (fun x ↦ exp (-z*x))

/-- Local expansion of would-be `-(Λ'/Λ)(1/2+z)` in right half-plane. -/
def logLaw (z : ℂ) : ℂ :=
  (∑' m, D.primeExp z m) - D.logQ / 2 -
    D.shiftSum (fun μ ↦ digammaℝ (1/2 + z + μ))

/-- Absolutely convergent and equal far to the right to a meromorphic function
with reflection and only simple poles. -/
def IsAnalytic : Prop :=
  ∃ g : ℂ → ℂ, Meromorphic g ∧
    (∀ z, g (-conj z) = -conj (g z)) ∧
    (∀ z, ((-1 : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt g z) ∧
    ∀ᶠ z in comap Complex.re atTop, Summable (D.primeExp z) ∧ D.logLaw z = g z

end OAI.NumberTheory.Langlands.ExplicitData

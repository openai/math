module

public import OAI.NumberTheory.BSD.C11.F.Quadratic
public import Mathlib.Analysis.Quaternion

set_option autoImplicit false

@[expose] public section
open scoped Quaternion

namespace OAI.NumberTheory.BSD.C11

/-- Ambient space for a score with row-type `ι`. Real quadratic separately in a
quaternionic probe at one column and a complex channel at one column. -/
abbrev Score (ι : Type*) :=
  QuadraticMap ℝ (ι → ℍ) (QuadraticMap ℝ (ι → ℂ) ℝ)

variable {ι : Type*}

/-- Nonnegativity, phase identities, and transverse vanishing. -/
structure IsScore (v : Score ι) : Prop where
  nonneg (z u) : 0 ≤ v z u
  rot (z u) : v z (Complex.I • u) = v z u
  right (q : ℍ) (hq : ‖q‖ = 1) (z : ι → ℍ) (u) : v (fun i => z i * q) u = v z u
  transverse (i : ι) (z : ι → ℍ) (hz : z i = 0) (u : ι → ℂ) (hu : ∀ j, j ≠ i → u j = 0) :
    v z u = 0

def Score.BoundedRank (a : ℕ) (v : Score ι) : Prop :=
  ∀ z n (u : Fin n → ι → ℂ),
    (∀ i j, (v z).associated (u i) (u j) = if i = j then 1 else 0) →
    n ≤ 4*a

end OAI.NumberTheory.BSD.C11

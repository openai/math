module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Cyclic-weight walks

We construct an additive length from a valuation on the coefficient ring by a
supremum over finite lists (cyclic-weight walks). Efficiently supplies length on
arbitrary modules, as needed in particular for the box entropy argument in Paper 1.
See `CyclicWalkGap.lean` for additivity and continuity.
-/

@[expose] public section
noncomputable section

namespace OAI.Combinatorics.Langlands

open scoped ENNReal

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A walk of given weight in Y modulo X: start at X, successively adjoin elements
`x` of Y; collect a weight `t` each time `x` survives (mod current span) multiplication
by coefficients of valuation less than `t`. -/
inductive ValWalk (v : R → ℝ≥0∞) (Y : Submodule R M) : Submodule R M → ℝ≥0∞ → Prop
| nil (X) : ValWalk v Y X 0
| step {X t u} (x : M) (hx : x ∈ Y) (pay : ∀ a : R, a • x ∈ X → t ≤ v a)
    (tail : ValWalk v Y (X ⊔ Submodule.span R {x}) u) : ValWalk v Y X (t + u)

/-- Directed length gap, measuring weight outside. -/
def valGap (v : R → ℝ≥0∞) (Y X : Submodule R M) : ℝ≥0∞ :=
  sSup {t | ValWalk v Y X t}

end OAI.Combinatorics.Langlands

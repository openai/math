module

public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tangent block polynomial
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG.Tangent

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- The tangent block polynomial (monic in y). -/
def poly (r : ℕ) (x y : R) := ∑ j ∈ Finset.range (r + 1), x^j * (x+y)^(r-j)

lemma map_poly {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (r : ℕ) (x y : R) :
    f (poly r x y) = poly r (f x) (f y) := by
  simp [poly]

end OAI.NumberTheory.Langlands.AG.Tangent

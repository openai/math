module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability.PortableDefs

/-!
# Portable: plenty of fresh places and neutrals

P1.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability


variable {R : Arith}

/-- The neutral length image fills the half-line. -/
def Sizes (R : Arith) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ X : R.Bundle, X.Neutral ∧ X.rank = t

/-- Off a prescribed set of places, there are uncountably many fresh places. -/
def Room (V : Set R.Place) : Prop :=
  ∃ (ι : Type) (_ : Uncountable ι) (v : ι → R.Place),
    (Pairwise fun i j => (v i).Coprime (v j)) ∧ (∀ i, (v i).weight = 1) ∧
    (∀ i, ∀ w ∈ V, (v i).Coprime w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Portability

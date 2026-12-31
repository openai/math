module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Density property of a pairing
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]

/-- A bounded score with finite-cost strict levels has a mate provided
it can be approximated from below (in mean) by mated scores. -/
def Dense (P : ScorePair L M) (d : L → EReal) : Prop :=
  ∀ f : Score L, f.Bounded → (∀ t, d (f.gt t) ≠ ⊥) →
    (∀ a < f.mean, ∃ g, (∃ y, P.rel g y) ∧ g ≤ f ∧ a < g.mean) →
      ∃ y, P.rel f y

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

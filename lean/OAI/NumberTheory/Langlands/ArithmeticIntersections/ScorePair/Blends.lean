module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair.Pair
public import OAI.NumberTheory.Langlands.Route

/-! # Combining tests by score addition -/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]

/-- Addition is allowed when the resulting source score is split and
has finite-cost strict levels. -/
def Blends (P : ScorePair L M) (d : L → EReal) : Prop :=
  ∀ ⦃x y x' y'⦄, P.rel x y → P.rel x' y' →
    Search.Split (x+x') → (∀ t, d ((x+x').gt t) ≠ ⊥) →
      P.rel (x+x') (y+y')

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ScorePair

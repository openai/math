module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-! Preservation of rationality in both directions and of degrees. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

variable {R S : Arith}

/-- Cut degrees (including −∞) are preserved. Weaker than strength in the
usc setting. In particular this says irrational cuts stay irrational. -/
def CutExact (m : Map R S) : Prop :=
  ∀ (A : R.Bundle) (p : A.Cut), (m.bundle A).d (m.g.sub p) = A.d p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

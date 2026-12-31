module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

/-!
# Ambient structure in the dense case (statement)
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Canonical specialization works under completeness and density. -/
class HaveCanSpec : Prop where
  good {R : Arith} [IsDense R] [Complete R] (v : R.Place) : v.canSpec.Good

attribute [instance] HaveCanSpec.good

/-- Tilt realization via small changes at coprime places.
The number of places matters, not their weights. -/
class HaveTiltTrick : Prop where
  ambient {R : Arith} [Full R] (v : ℕ → R.Place)
    (h : Pairwise fun i j => (v i).Coprime (v j)) : Ambient R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

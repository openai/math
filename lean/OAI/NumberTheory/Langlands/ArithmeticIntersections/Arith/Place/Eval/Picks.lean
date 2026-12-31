module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation

/-! Sector selection criterion. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {u : R.Place}

/-- For grouped places, criterion that an evaluation selects `v`. -/
def Picks (e : u.Eval) (v : R.Place) : Prop :=
  0 < e.len (v.window 0 1)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowClass

/-! # Bundle category with rational morphisms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith)

def ratClass : ArrowClass R where
  allows := Bundle.Rat
  integral {_ _ _} := Bundle.Integral.rat
  seq {_ _ _ _ _} := Bundle.Rat.seq
  add {_ _ _ _} := Bundle.Rat.add
  tensor {_ _ _ _ _ _} := Bundle.Rat.tensor

/-- Bundles with rational arrows. See also `R.ratClass.incl`, `.gen`,
`.inclT`, `.genT`. -/
abbrev RatCat : Ac := R.ratClass.cat

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

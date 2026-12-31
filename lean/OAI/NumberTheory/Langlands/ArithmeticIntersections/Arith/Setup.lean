module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RowCost
public import OAI.NumberTheory.Langlands.LMS.ArithSetup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) [HaveSun] [Full R]

/-- Arithmetic setup for minimization on neutral rows with given places. -/
abbrev setup {V} (f : V → R.Place) : LMS.ArithSetup R.B V where
  G := R.generic
  L v := (f v).system
  sun v := (f v).canSun
  wt v := (f v).weight
  height := R.rowCost
  Neutral A := A.bdl.Neutral

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


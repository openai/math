module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.AF.Wire
public import OAI.NumberTheory.Langlands.TFun
public import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-! Wire systems of generic cuts in an arithmetic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) {C : Ac.{0}} [Tensor C]

/-- Generic cuts. -/
abbrev wireSys : WireSys R.G :=
  WireSys.ofCategory R.G

/-- Generic cuts on wires over a given constant system. -/
abbrev wireOver (F : TFun C R.B) : WireSys C :=
  (F.seq R.genT).wireSys

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

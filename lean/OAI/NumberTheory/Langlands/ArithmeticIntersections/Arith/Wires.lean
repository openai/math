module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WireSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-! Generic cuts on neutral wires. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith) [R.NeutralTensor]

/-- The system of all generic cuts on neutral wires.
Note the wire arrows are *integral* only. -/
abbrev wires : WireSys R.N :=
  R.wireOver R.nInclT

/-- Degree on ambient cuts on wires. -/
def wireDeg {X : R.N} (p : R.wires.pred X) : EReal :=
  (R.ofN X).d p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

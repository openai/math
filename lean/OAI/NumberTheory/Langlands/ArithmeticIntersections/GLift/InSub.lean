module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.RegsNeutral
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.WireSys.Sub

/-! Horizontal flags. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

open EN Arith

variable {R : Arith} {K : LabelKit} [HaveSys] [LengthComplete R.G] [R.NeutralTensor]
    {N : Sky K R}

def InSub (G : GLift N) (U : R.wires.Sub) (A : Lab K) (x : State N.gen A) : Prop :=
  ∀ t s, U.mem (X := (G.regs t).onNeutral A) ((G.flag t x).ge s)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

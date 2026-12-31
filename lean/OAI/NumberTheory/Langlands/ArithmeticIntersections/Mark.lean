module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Tape.TapeRun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen.ScreenRun
public import OAI.NumberTheory.Langlands.MarkingBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stencil

/-! # Markings of recordings -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections
open Arith Meters Selection

variable {B : Base} [HaveSys] [LengthComplete B.R.G]
    {K : LabelKit} {T : Script K} {o : Loom K}

/-- The marking on a run, given a stencil. -/
def Selection.Run.mark {F} (P : Run B T F) (d : Stencil T.samples) : Marking B :=
  fun p ω S U => d.gens p S U ω.system F.row (P.eval ω)

/-- Mark at all scales. -/
def Selection.Tape.mark {S : Stage B o} (P : Tape S T)
    (d : Stencil T.samples) : Marking B :=
  ⨆ t, (P.run t).mark d

def Sky.Screen.mark {N : Sky K B.R} (M : Screen B N T) (G : GLift N)
    (d : Stencil T.samples) : Marking B :=
  ⨆ t, (M.run G t).mark d

end OAI.NumberTheory.Langlands.ArithmeticIntersections

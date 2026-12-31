module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Run
public import OAI.NumberTheory.Langlands.Screen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.GLift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen
open Selection Arith Meters

variable {B : Base} {K : LabelKit} {T : Script K} [HaveSys]
  [LengthComplete B.R.G] {N : Sky K B.R}

def run (M : Screen B N T) (G : GLift N) (t : PosReal) :
    Run B T (G.regs t) where
  line := (G.gen t).line
  shot i := G.gen t (M.shot i)
  sample i := G.loc t _ (M.sample i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Screen


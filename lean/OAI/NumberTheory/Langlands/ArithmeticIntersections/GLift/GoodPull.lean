module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Pull
import OAI.NumberTheory.Langlands.EN.PrintWorld.WorldPrintPull

/-! # Gaussian lift restricts along relabelling -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open EN Arith

variable {K L : LabelKit} {R : Arith} [HaveSun] [Full R]
    {N : Sky L R} (G : GLift N) [G.Good]

instance (F : KitFun K L) : (G.pull F).Good where
  solar t v _ x := G.solar t v (repeated x)
  restrict t _ _ h _ x := G.restrict t h (repeated x)
  mapsMin f h t := (G.mapsMin f h t).pull F

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

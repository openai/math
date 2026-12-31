module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Cue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good

/-! Access to cue inequalities. -/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift
open Arith EN

class CueAPI : Prop where
  cues {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R}
    (G : GLift N) [G.Good] : G.Cues
  cuesAt {K : LabelKit} {R : Arith} [HaveSun] [Full R] {N : Sky K R}
    (G : GLift N) [G.Good] : G.CuesAt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift

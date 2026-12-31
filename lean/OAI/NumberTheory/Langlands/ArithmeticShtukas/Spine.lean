module

public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.SolutionAPI

/-!
# P5: existence of solutions

Quantify over valid towers, using their canonical arithmetic stabilizers.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

class Spine : Prop extends _root_.OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabilizers where
  solutions {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : HasSolutions T.K

attribute [instance] Spine.solutions

end OAI.NumberTheory.Langlands.ArithmeticShtukas

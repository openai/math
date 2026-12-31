module

public import OAI.NumberTheory.Langlands.EvalTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Motion

public section

namespace OAI.NumberTheory.Langlands.Base.Preserves
open ArithmeticIntersections Arith

theorem artin_extend [EvalMPAPI] {B C : Base} {m : Map B.R C.R}
    (h : B.Preserves C m) (F : GField) :
    (B.artin F).extend m C.P = C.artin F := by
  unfold PrimeMotion.extend
  exact congrArg (PrimeMotion.mk _) (funext fun p => funext (h.artin_eval F p))

end OAI.NumberTheory.Langlands.Base.Preserves

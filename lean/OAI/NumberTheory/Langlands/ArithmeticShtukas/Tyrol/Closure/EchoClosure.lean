module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Carol
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mitten.RefrainClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol.EchoProof

/-! # EchoLaw closure -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

attribute [local instance]
  Mitten.encoreLaw

theorem Closure.echoLaw : EchoLaw := by
  exact Tyrol.echoLaw

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tyrol

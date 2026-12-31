module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QevalAPI
import OAI.NumberTheory.Langlands.QevalProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.QExtendClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReflectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ECClosure.SaturationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.CenterClosure
import OAI.NumberTheory.Langlands.LMS.Close

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

public theorem QevalAPI.proved : QevalAPI := by
  have := Arith.ReflectionAPI.proved
  have := Arith.ECClosure.hullAPI
  have := qExtendAPI
  have := Arith.EvalExtreme.proved
  have := LMS.centerAPI.{0}
  have := LMS.dichotomyAPI.{0}
  exact qeval_of

end OAI.NumberTheory.Langlands.ArithmeticIntersections

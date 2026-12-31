module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompletionBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SeqMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure

/-! Closure: existence of form completion -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem HaveFormCompletion.proved : HaveFormCompletion := by
  exact @haveFormCompletionProof envelopeAPI LiftAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

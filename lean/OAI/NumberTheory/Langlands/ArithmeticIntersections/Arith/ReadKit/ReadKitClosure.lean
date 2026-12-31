module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKitProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalConvolution.EvalConvClosure
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.RevalueClosure

/-!
# Closure for ReadKit
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem ReadKit.proved : ReadKit := by
  have := LMS.completionTheory.{0}
  have := EvalRank.proved
  have := EvalConvolution.proved
  exact readKit

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

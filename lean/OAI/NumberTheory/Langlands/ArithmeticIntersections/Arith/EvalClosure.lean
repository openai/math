module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StateSimplex
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.StateConvolution
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalStripVariance
import OAI.NumberTheory.Langlands.LMS.CompletionExists
import OAI.NumberTheory.Langlands.LMS.RevalueClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure

/-!
# Closure: evaluation simplex and specialization length
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem EvalSimplex.proved : EvalSimplex := by
  have := LMS.completionTheory.{0}
  have := LMS.dichotomyAPI.{0}
  exact .of_tensorizes fun _ => fun _ h => h.tensorizes_of_extreme LMS.convolutionAPI

theorem EvalExtreme.proved : EvalExtreme := EvalSimplex.proved.toEvalExtreme

theorem EvalRank.proved : EvalRank := by
  have := EvalSimplex.proved
  exact .of_simplex

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

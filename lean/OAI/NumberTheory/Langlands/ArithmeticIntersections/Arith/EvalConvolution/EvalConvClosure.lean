module

public import OAI.NumberTheory.Langlands.MixedProduct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalClosure
import OAI.NumberTheory.Langlands.LMS.DichotomyClosure
import OAI.NumberTheory.Langlands.LMS.ConvolutionClosure

/-!
# Arithmetic evaluation convolution
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


theorem EvalConvolution.proved : EvalConvolution := by
  have := EvalExtreme.proved
  have := LMS.dichotomyAPI.{0}
  exact .of_extreme LMS.convolutionAPI

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith


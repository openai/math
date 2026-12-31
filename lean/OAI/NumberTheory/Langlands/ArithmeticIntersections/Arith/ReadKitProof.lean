module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
public import OAI.NumberTheory.Langlands.MixedProduct
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SolarModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.PrismCarries

/-!
# Read kit from mixed products
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

theorem readKit [LMS.RevalueAPI.{0}] [LMS.CompletionTheory.{0}]
    [EvalRank] [EvalConvolution] :
    ReadKit where
  has_prismatic s _ _ hl := s.prismatic_focus hl
  can_read s _ _ hl := by
    cases hl with
    | total =>
      exact s.canRead_of_compatible s.compatible_prismSystem (fun A => s.prismSystem_model A)
        (fun B _ h g => (s.prismSystem_model B).carries h g)
    | eval e =>
      exact s.canRead_of_compatible (s.compatible_prismEval e) (s.prismEval_model e)
        (fun B _ h g => (s.prismEval_model e B).carries h g)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

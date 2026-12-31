module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineExpr.LineLiftResult
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.LineIso

/-! Proof of line lifting -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

public theorem lineLiftAPI [TensorExtension.{0}] [HasDenseExtensions.{0}] [LiftAPI] [SquareAPI] :
    LineLiftAPI where
  lift F G h l l' := LineExpr.lift F G l l' h
  iso _ m n hF := m.iso_of_expr n hF

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

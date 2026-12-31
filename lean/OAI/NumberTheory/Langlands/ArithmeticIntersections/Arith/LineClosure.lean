module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLiftProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineResolutionProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EnvelopeClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.CategoryTheory.Langlands.DensityClosure

/-! Closure module, line resolution and line lifting. -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

public theorem LineResolutionAPI.proved : LineResolutionAPI := by
  exact @lineResolutionProof envelopeAPI LiftAPI.proved
    HasWireRealizations.proved HasWireExtensions.proved

public theorem LineLiftAPI.proved : LineLiftAPI := by
  exact @lineLiftAPI tensorExtension denseExtensions LiftAPI.proved SquareAPI.proved

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

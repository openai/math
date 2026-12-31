module

public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLiftProof
import OAI.CategoryTheory.Langlands.DenseClosure
import OAI.CategoryTheory.Langlands.DensityClosure
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LiftAPI.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairingProof

/-! Closure: lifting based maps -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open CategoryTheory.Langlands

public theorem BasedLifts.proved : BasedLifts := by
  exact ⟨@basedLiftProof tensorExtension denseExtensions HasWireExtensions.proved
    LiftAPI.proved PairingAPI.proved⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

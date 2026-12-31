module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Bloom.InterpolationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.VisibilityClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Upgrade
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BudTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SurveyClosure

/-! # Bloom closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

public theorem bloom : Bloom := by
  have _ := visibility
  have _ := zoomExists
  have _ := zoomGeometry
  have _ := surveyTheory
  have _ := budTheory
  exact ⟨fun T w d h => T.strong_of_bud w (BudTheory.bud T h.sat w d)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

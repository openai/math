module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.WeakEnergy
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TinyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.PowerVia
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.VisibilityClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.BloomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SurveyClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotRecoveryClosure

/-!
# Stabilization to energy
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

public theorem recoveryKit : SlotRecovery := by
  have := visibility
  have := zoomExists
  have := zoomGeometry
  have := surveyTheory
  exact slotRecovery

public theorem tinyBumps : TinyBumps := by
  have := recoveryKit
  exact tinyBumpsVia

public theorem power : WeakEnergy := by
  have := recoveryKit
  have := bloom
  exact powerVia

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

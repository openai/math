module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Detection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure

/-!
# Closure of `Detection`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Target. -/
theorem detection : Detection := by
  let := zoomExists
  let := zoomGeometry
  let := deltaTheory
  constructor
  intro G ι _ _ _ _ _ _ _ _ _ S A
  let := replayer S 1
  exact ⟨fun h => h.smallTests, fun h => h.stations.exists_iso⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SectionTheory
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Spar.SparReplay

/-!
# Closure of `SectionTheory`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

theorem sectionTheory : SectionTheory := by
  let := zoomExists
  let := zoomGeometry
  constructor
  intro G ι _ _ _ _ _ _ _ _ _ S A
  let := replayer S 2
  exact Spar.sectionLaws Slots.Scene.stations

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

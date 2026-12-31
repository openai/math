module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Diagram
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DeltaTheoryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure

/-!
# Horizontal extension
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable {A : Slots G ι S}
variable [T2Space G] [SecondCountableTopology G]

/-- P1 stabilization:extension. -/
theorem Scene.extends_all [Infinite ι] (h : A.Scene) : A.Extends := by
  let := zoomExists
  let := zoomGeometry
  let := deltaTheory
  let := replayer S 1
  exact riseLaws.extends_all h.stations

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

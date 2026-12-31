module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Slide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TowerSlide
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ArrowTheoryClosure

/-!
# Proof of Slide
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

theorem Scene.slide [Uncountable ι] (h : A.Scene) : A.Slide := by
  let := zoomExists
  let := zoomGeometry
  let := replayer S 1
  let := arrowTheory
  exact h.stations.slide

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

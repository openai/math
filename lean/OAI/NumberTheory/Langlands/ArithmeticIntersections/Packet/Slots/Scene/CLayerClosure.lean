module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CarrierLayer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.TowerCarrier
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure

/-!
# Carrier-layer closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {S : Space}
variable [T2Space G] [SecondCountableTopology G]
variable [Zoom] [ZoomGeometry]
variable [Uncountable ι] {A : Slots G ι S}

theorem Scene.cLayer (h : A.Scene) : A.CLayer := by
  let := replayer S 1
  let := detection
  exact h.stations.layer

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

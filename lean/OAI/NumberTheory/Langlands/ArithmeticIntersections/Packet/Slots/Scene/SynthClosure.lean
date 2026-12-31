module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CarrierLayer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.NeedleMain
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Scene.CLayerClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.DetectionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.StationsClosure

/-!
# Synthesis closure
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

theorem Scene.synth (h : A.Scene) : A.Synth := by
  let := replayer S 1
  let := detection
  exact h.stations.synth h.cLayer

end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

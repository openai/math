module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Band
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomIndex

/-!
# A choice of symmetric thin bands

We pair a large and a tiny strip to avoid doubling prerequisites.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
open scoped Topology

variable (G : Type) [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Sequence of thin bands with matched pairs of test strips. -/
structure Lens where
  f : ZIdx → Profile G
  big : ZIdx → Strip G
  tiny : ZIdx → Strip G
  symm (i) : (f i).dual = f i
  band : Band thinU.f 1 f zMass
  test (i) : Test (f i) (big i) (tiny i)
  big_le (i) : (big i).mass ≤ zMass i
  tiny_le (i) : (tiny i).mass ≤ zMass i
  big_lim : Tendsto (fun i => (big i).mass / zMass i) thinU.f (𝓝 1)
  big_thin : Tendsto big thinU.f (thin 1)
  tiny_thin : Tendsto tiny thinU.f (thin 1)

/-- Geometry theorem (proof separate). -/
class ZoomGeometry : Prop where
  lens_exists (G : Type) [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G] : Nonempty (Lens G)

variable [T2Space G] [SecondCountableTopology G]

def lens [ZoomGeometry] : Lens G := Classical.choice (ZoomGeometry.lens_exists G)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Visibility
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomGeometry

/-!
# A lens-specific variant of Visibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup
open scoped Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

def Lens.Edge (L : Lens G) (X : Profile G) (w g : Profile G → ℝ) : Prop :=
  ∀ H : Profile G, H ≤ X →
  ∃ p : ZIdx → Profile G → ℝ,
    (∀ Y : Profile G, H ≤ Y → Y ≤ X →
      Tendsto (fun i => p i Y / zMass i) thinU.f (𝓝 0)) ∧
    (∀ᶠ i in thinU.f, ∀ Y C : Profile G, H ≤ Y → Y + C ≤ X →
      ∀ s t : Strip G, Test (L.f i) s t → C ≤ s.profile → t.mass ≤ zMass i →
      (w (Y+C) - w Y) * (g (H+t.profile) - g H) ≤
        (p i (Y+C) - p i Y) + (zMass i - t.mass) * C.mass)

class LensVisibility : Prop where
  zero {G : Type} [TopologicalSpace G] [MeasurableSpace G]
    [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G]
    {L : Lens G} {X : Profile G} {w g : Profile G → ℝ}
    (hw : Potential w) (hg : Potential g)
    (hX : ∀ Y, Y ≤ X → Y.mass < X.mass → w Y < w X)
    (e : L.Edge X w g) :
    g X = 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Forum

/-!
# Interpolation input
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Langlands


open Set Filter Langlands.TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {ι : Type}

/-- Partial interpolation laws at width d: union, shortfall bound and one cell
on which strip lengths already exact through total width. -/
structure UnitPrep (S : RankPP Mat) (d : ℝ) (slot : MP G ι → S.pred Mat.one) : Prop where
  sup (f g : MP G ι) : slot (f ⊔ g) = slot f ⊔ slot g
  zero : slot 0 = ⊥
  short (f g : MP G ι) : d * S.len.gap (slot f) (slot g) ≤ (f - g).mass
  pulse : ∃ c : Cell G, ∀ f : MP G ι, (∀ i, ∃ a, f i = c.strip a) → f.mass ≤ d →
    d * S.len (slot f) = f.mass

/-- From the partial laws and forum hypotheses to the full interpolation laws. -/
class PrepTheory : Prop where
  length {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G]
    {S : Space} (T : PreForum G ℤ S) (w : T.Weak)
    (u : ∀ p : Pack, UnitPrep S p.size (T.slot p)) :
    UnitMDS S T.slot

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

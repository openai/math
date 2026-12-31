module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.KneeLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutRank

/-!
# Seed estimates: interface before comparison
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space}
    {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

namespace Slots

variable (A : Slots G ι S)

/-- Seed estimates on the chart pair for a band. -/
abbrev Seed (P Q : Chart G ι) (b : Band l z f m) :=
  Seam.Seed b P.width Q.width (fun a => A.tri P Q (f a)) (fun a => A.kernel P Q (f a))

/-- Law of seam projections for knees, aligned if p. -/
abbrev Law (P Q : Chart G ι) (b : Band l z f m) :=
  Seam.Law b P.width Q.width (fun a => A.tri P Q (f a)) (fun a => A.kernel P Q (f a))

/-- Seed estimates on parent packets. To prove from pricing; in turn
feeds comparison, leading to triangle covariance. -/
structure Seeded : Prop where
  mds : A.MDS
  mobile : A.Mobile
  seed {α : Type} {l : Filter α} [l.NeBot] {z f m} {p q : Pack}
      (sep : p.wire ≠ q.wire) (b : Band l z f m) :
    A.Seed p.chart q.chart b

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

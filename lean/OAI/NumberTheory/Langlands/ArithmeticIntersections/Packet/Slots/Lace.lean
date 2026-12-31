module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.KneeLaw

/-!
# A subobject family with seam law in a slot box
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : RankPP Mat}

namespace Slots

variable (A : Slots G ι S) (P Q : Chart G ι)

/-- Part of D killed by cutting both charts. -/
def lost (D : Cut S) (X Y : MP G ι) : Cut S :=
  D ⊓ (A.box (P.cut X) (Q.cut Y)).lo

variable {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

/-- A family in a box, with the seam law. Instantiated by full triangles
or by sparse samples. For the full law take `align := False`. -/
structure Lace (b : Band l z f m) (D : α → Cut S) (align : Prop) : Prop
    extends Seam.Law b P.width Q.width D (fun a => A.lost P Q (D a)) align where
  has (a : α) : (A.box P Q).Has (D a)

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

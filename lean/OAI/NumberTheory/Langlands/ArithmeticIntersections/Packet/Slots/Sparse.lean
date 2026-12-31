module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Draw

/-!
# Paying for sparse samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

variable (A : Slots G ι S) (P Q : Chart G ι)

/-- Rank in every subsample pays the horizontal tax times total vertical mass. -/
def Sparse (tax : ℝ) (u : Set (Vote G ι)) : Prop :=
  ∀ v : Finset (Vote G ι), ↑v ⊆ u →
    (∑ i ∈ v, i.s.mass) * tax ≤ (A.draw P Q v).rk

theorem sparse_zero (u) : A.Sparse P Q 0 u := by
  intro v _
  rw [mul_zero]
  exact Cut.rk_nonneg _

theorem draw_finset (v : Finset (Vote G ι)) :
    A.draw P Q v = (A.box P Q).lo ⊔ v.sup (A.piece P Q) :=
  le_antisymm (A.draw_le P Q le_sup_left (fun _ h => (Finset.le_sup (f := A.piece P Q) (s := v) h).trans le_sup_right))
    (sup_le (A.has_draw ..).1 (Finset.sup_le fun _ h => A.piece_le_draw P Q h))

end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

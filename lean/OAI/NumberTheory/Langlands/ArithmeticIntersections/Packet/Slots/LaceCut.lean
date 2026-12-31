module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Lace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Seam.KneeAligned
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.MP.MPMass

/-!
# Seam kernel laws after cutting the charts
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

variable {A : Slots G ι S} {P Q : Chart G ι} {D E : Cut S} {U V : MP G ι}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem gap_lost (A : Slots G ι S) (P Q : Chart G ι) (D : Cut S) (X Y) :
    D.gap (A.lost P Q D X Y) = D.gap (A.box (P.cut X) (Q.cut Y)).lo := by
  simp only [lost, Cut.gap_def, ← inf_assoc, inf_idem]

theorem lost_proj (h : A.MDS)
    (e : E = D ⊔ (A.box (P.cut U) (Q.cut V)).lo) (X Y) :
    A.lost (P.cut U) (Q.cut V) E X Y =
      A.lost P Q D (U+X) (V+Y) ⊔ (A.box (P.cut U) (Q.cut V)).lo := by
  rw [lost, lost, ← P.cut_cut, ← Q.cut_cut, e, sup_comm, sup_comm (_ ⊓ _) _]
  exact sup_inf_assoc_of_le _ (h.box_cut X Y).lo_le

theorem gap_lost_proj (h : A.MDS)
    (e : E = D ⊔ (A.box (P.cut U) (Q.cut V)).lo) (X Y) :
    E.gap (A.lost (P.cut U) (Q.cut V) E X Y) =
      D.gap (A.lost P Q D (U+X) (V+Y)) := by
  rw [gap_lost, gap_lost, ← P.cut_cut, ← Q.cut_cut,
    Cut.gap_eq, Cut.gap_eq, e, sup_assoc, sup_eq_right.mpr (h.box_cut X Y).lo_le]

namespace Lace

variable {α : Type} {l : Filter α} {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}

omit [CompactSpace G] in
private theorem combine_add (z : TimeGroup G) (U V X Y : MP G ι) :
    Seam.combine z (U + X) (V + Y) = Seam.combine z U V + Seam.combine z X Y := by
  rw [Seam.combine, Seam.combine, Seam.combine, MP.zoom_add, add_add_add_comm]

private theorem bend_add {U V X Y X₀ Y₀}
    (k : Seam.Bend False l z m (P.cut U).width (Q.cut V).width X Y X₀ Y₀) :
    Seam.Bend False l z m P.width Q.width (fun a => U + X a) (fun a => V + Y a)
      (U + X₀) (V + Y₀) := by
  rw [P.width_cut, Q.width_cut] at k
  exact ⟨k.toKnee.add_left, False.elim, False.elim⟩

theorem cut {b : Band l z f m} {D E : α → Cut S}
    (w : A.Lace P Q b D False)
    (h : A.MDS) (has : ∀ a, (A.box (P.cut U) (Q.cut V)).Has (E a))
    (e : ∀ᶠ a in l, E a = D a ⊔ (A.box (P.cut U) (Q.cut V)).lo) :
    A.Lace (P.cut U) (Q.cut V) b E False where
  has := has
  loss k := by
    refine (w.loss (bend_add k)).transfer (e.mono fun a ea => ?_)
    rw [gap_lost_proj h ea]
    simp only [Seam.target, Chart.width_cut, MP.mass_add, sub_add_eq_sub_sub]
  gap {_ _ _ _} k {_ _ _ _} k' := by
    refine (w.gap (bend_add k) (bend_add k')).transfer (e.mono fun a ea => ?_)
    rw [lost_proj h ea, lost_proj h ea, combine_add, combine_add,
      add_tsub_add_eq_tsub_left]
    refine sub_le_sub ((Cut.gap_sup ..).trans ?_) le_rfl
    simp

end Lace
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

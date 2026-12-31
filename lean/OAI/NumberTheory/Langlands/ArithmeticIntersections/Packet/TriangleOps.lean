module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWrap
public import OAI.NumberTheory.Langlands.Profile.Lower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Apart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutMobile
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TestTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Triangle symmetry, covariance, and projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type}

namespace Slots

section
omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
variable {S : PP Mat} (A : Slots G ι S) (P Q : Chart G ι)

theorem box_comm : A.box P Q = A.box Q P := Ivl.tensor_comm ..

theorem rect_comm (X Y) : A.rect P Q X Y = A.rect Q P Y X := Ivl.rect_comm ..

theorem menu_comm {κ : Type} [Fintype κ] (X Y : κ → MP G ι) :
    A.menu P Q X Y = A.menu Q P Y X := by
  simp only [menu, box_comm A P Q, rect_comm A P Q]

end

variable {S : PP Mat} in
theorem tile_comm (A : Slots G ι S) (P Q : Chart G ι) (i s t) :
    A.tile P Q i s t = A.tile Q P i t s := A.rect_comm ..

section
variable {S : RankPP Mat} [S.Complete] (A : Slots G ι S) (P Q : Chart G ι)

theorem triOn_dual (f : Profile G) (E) :
    A.triOn P Q f.dual E = A.triOn Q P f E := by
  refine le_antisymm (A.triOn_le_of _ _ ?_ ?_) (A.triOn_le_of _ _ ?_ ?_)
  · rw [A.box_comm]
    exact (A.has_triOn ..).1
  · intro i hi s t h
    rw [A.tile_comm]
    exact A.tile_le_triOn Q P hi ((test_dual ..).mp h)
  · rw [A.box_comm]
    exact (A.has_triOn ..).1
  · intro i hi s t h
    rw [A.tile_comm]
    exact A.tile_le_triOn P Q hi ((test_dual ..).mpr h)

theorem tri_dual (f : Profile G) : A.tri P Q f.dual = A.tri Q P f :=
  A.triOn_dual ..

theorem kernel_dual (f : Profile G) (X Y) :
    A.kernel P Q f.dual X Y = A.kernel Q P f Y X := by
  rw [kernel, kernel, A.tri_dual, A.box_comm]

theorem triOn_lower (f : Profile G) (E) : A.triOn P Q f.lower E = A.triOn P Q f E := by
  refine le_antisymm (A.triOn_mono _ _ (Profile.lower_le _) Subset.rfl)
    (A.triOn_le_of P Q (A.has_triOn ..).1 ?_)
  intro i hi s t h
  apply A.tile_le_triOn P Q hi
  rwa [test_iff_lt_lower, Profile.lower_eq f.lowerSemicontinuous_lower, ← test_iff_lt_lower]

theorem tri_lower (f : Profile G) : A.tri P Q f.lower = A.tri P Q f :=
  A.triOn_lower ..

end

namespace Mobile

variable {S : Space} {A : Slots G ι S} (h : A.Mobile) (g : Sym) (P Q : Chart G ι)
include h

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem smul_box : g • A.box P Q = A.box (g • P) (g • Q) := by
  rw [box, Ivl.smul_tensor, h.smul_obj, h.smul_obj, box]

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
private theorem smul_lo : g • (A.box P Q).lo = (A.box (g • P) (g • Q)).lo := by
  rw [← h.smul_box]; rfl

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem smul_rect (X Y) :
    g • A.rect P Q X Y = A.rect (g • P) (g • Q) X Y := by
  rw [rect, Cut.smul_rect, h.smul_obj, h.smul_obj, h.smul_slot, h.smul_slot, rect]

theorem smul_tile (i s t) :
    g • A.tile P Q i s t = A.tile (g • P) (g • Q) i s t :=
  h.smul_rect ..

private theorem le_smul (f E) :
    A.triOn (g • P) (g • Q) f E ≤ g • A.triOn P Q f E := by
  refine A.triOn_le_of _ _ ?_ ?_
  · rw [← h.smul_lo, Cut.smul_le_smul]
    exact (A.has_triOn ..).1
  · intro i hi s t ht
    rw [← h.smul_tile, Cut.smul_le_smul]
    exact A.tile_le_triOn P Q hi ht

theorem smul_triOn (f E) :
    g • A.triOn P Q f E = A.triOn (g • P) (g • Q) f E := by
  refine le_antisymm ?_ (h.le_smul ..)
  rw [← Cut.smul_le_smul g⁻¹, inv_smul_smul]
  simpa only [inv_smul_smul] using h.le_smul g⁻¹ (g • P) (g • Q) f E

theorem smul_tri (f) :
    g • A.tri P Q f = A.tri (g • P) (g • Q) f :=
  h.smul_triOn ..

theorem smul_kernel (f X Y) :
    g • A.kernel P Q f X Y = A.kernel (g • P) (g • Q) f X Y := by
  rw [kernel, Cut.smul_inf, h.smul_tri, h.smul_lo]
  rfl

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem smul_menu {κ : Type} [Fintype κ] (X Y : κ → MP G ι) :
    g • A.menu P Q X Y = A.menu (g • P) (g • Q) X Y := by
  have aux (s : Finset κ) :
      g • (s.sup fun k => A.rect P Q (X k) (Y k)) =
        s.sup fun k => A.rect (g • P) (g • Q) (X k) (Y k) := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert k s _ ih => rw [Finset.sup_insert, Finset.sup_insert, Cut.smul_sup, h.smul_rect, ih]
  rw [menu, menu, Cut.smul_sup, h.smul_lo, aux]

end Mobile
end Slots

section
variable {S : Space} {A : Slots G ι S} (h : A.Mobile) {P Q : Chart G ι}
    {s : Set Wire} {Z : Type*} [MulAction Sym Z] {z : Z}

namespace Supports
variable (hp : Supports s P) (hq : Supports s Q)
include h hp hq

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem box : Supports s (A.box P Q) :=
  (hp.prod hq).map (fun pq => A.box pq.1 pq.2) fun _ => (h.smul_box ..).symm

theorem tri (f) : Supports s (A.tri P Q f) :=
  (hp.prod hq).map (fun pq => A.tri pq.1 pq.2 f) fun _ => (h.smul_tri ..).symm

theorem kernel (f X Y) : Supports s (A.kernel P Q f X Y) :=
  (hp.prod hq).map (fun pq => A.kernel pq.1 pq.2 f X Y) fun _ => (h.smul_kernel ..).symm

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem menu {κ : Type} [Fintype κ] (X Y : κ → MP G ι) : Supports s (A.menu P Q X Y) :=
  (hp.prod hq).map (fun pq => A.menu pq.1 pq.2 X Y) fun _ => (h.smul_menu ..).symm

end Supports

namespace Apart
variable (hp : Apart z P) (hq : Apart z Q)
include h hp hq

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem box : Apart z (A.box P Q) :=
  (hp.prod hq).map (fun pq => A.box pq.1 pq.2) fun _ => (h.smul_box ..).symm

theorem tri (f) : Apart z (A.tri P Q f) :=
  (hp.prod hq).map (fun pq => A.tri pq.1 pq.2 f) fun _ => (h.smul_tri ..).symm

theorem kernel (f X Y) : Apart z (A.kernel P Q f X Y) :=
  (hp.prod hq).map (fun pq => A.kernel pq.1 pq.2 f X Y) fun _ => (h.smul_kernel ..).symm

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem menu {κ : Type} [Fintype κ] (X Y : κ → MP G ι) : Apart z (A.menu P Q X Y) :=
  (hp.prod hq).map (fun pq => A.menu pq.1 pq.2 X Y) fun _ => (h.smul_menu ..).symm

end Apart

end

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem MP.add_single_sup {X : MP G ι} {i : ι} {f : Profile G}
    (e : X i = 0) :
    X + Finsupp.single i f = X ⊔ Finsupp.single i f := by
  classical
  ext1 j
  change X j + _ = X j ⊔ Finsupp.single i f j
  by_cases h : j = i
  · rw [h, e, zero_add, sup_eq_right.mpr (by exact bot_le)]
  · rw [Finsupp.single_eq_of_ne h, add_zero, sup_eq_left.mpr (by exact bot_le)]

namespace Slots

variable {S : Space} {A : Slots G ι S} {P Q : Chart G ι}

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem box_cut_lo (X Y : MP G ι) :
    (A.box (P.cut X) (Q.cut Y)).lo =
      A.slot P X ⊗ᵤ (A.obj Q).hi ⊔ (A.obj P).hi ⊗ᵤ A.slot Q Y := rfl

omit [Group G] [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G] in
theorem box_cut_hi (X Y : MP G ι) :
    (A.box (P.cut X) (Q.cut Y)).hi = (A.box P Q).hi := rfl

namespace MDS

variable (h : A.MDS)
include h

theorem box_cut (X Y : MP G ι) :
    (A.box (P.cut X) (Q.cut Y)).IsQuot (A.box P Q) :=
  ⟨sup_le_sup (Cut.tensor_mono (h.has_slot P X).1 le_rfl)
    (Cut.tensor_mono le_rfl (h.has_slot Q Y).1), rfl⟩

theorem rect_cut (m : A.Mobile) (hp : P.wire ≠ Q.wire)
    {X Y x y : MP G ι} (e : X + x = X ⊔ x) (e' : Y + y = Y ⊔ y) :
    A.rect (P.cut X) (Q.cut Y) x y =
      A.rect P Q x y ⊔ (A.box (P.cut X) (Q.cut Y)).lo := by
  let d := (A.box (P.cut X) (Q.cut Y)).lo
  change (_ ⊗ᵤ _ ⊔ d) = ((_ ⊗ᵤ _ ⊔ (A.box P Q).lo) ⊔ d)
  rw [sup_assoc, sup_eq_right.mpr (h.box_cut X Y).lo_le, A.slot_cut, A.slot_cut,
    e, h.slot_sup]
  have a := Chart.apart_iff.mpr hp
  have t (R T) : Apart (A.slot P R) (A.slot Q T) := m.apart_slot (m.apart_slot a.symm R).symm T
  have k : A.slot P X ⊗ᵤ A.slot Q (Y + y) ≤ d :=
    (Cut.tensor_mono le_rfl (A.slot_le ..)).trans le_sup_left
  have k' : A.slot P x ⊗ᵤ A.slot Q Y ≤ d :=
    (Cut.tensor_mono (A.slot_le ..) le_rfl).trans le_sup_right
  rw [Cut.sup_tensor (A.bare_slot ..) (t ..).symm (t ..).symm,
    sup_comm _ (_ ⊗ᵤ _), sup_assoc, sup_eq_right.mpr k, e', h.slot_sup,
    Cut.tensor_sup (A.bare_slot ..) (A.bare_slot ..) (t ..) (t ..),
    sup_comm _ (_ ⊗ᵤ _), sup_assoc, sup_eq_right.mpr k']

theorem triOn_cut (m : A.Mobile) (hp : P.wire ≠ Q.wire) (f : Profile G)
    {E : Set ι} {X Y : MP G ι} (d : ∀ i ∈ E, X i = 0 ∧ Y i = 0) :
    A.triOn (P.cut X) (Q.cut Y) f E =
      A.triOn P Q f E ⊔ (A.box (P.cut X) (Q.cut Y)).lo := by
  have eq (i : ι) (hi : i ∈ E) (s t) :
      A.tile (P.cut X) (Q.cut Y) i s t =
        A.tile P Q i s t ⊔ (A.box (P.cut X) (Q.cut Y)).lo :=
    h.rect_cut m hp (MP.add_single_sup (d i hi).1) (MP.add_single_sup (d i hi).2)
  have lo := (A.has_triOn (P.cut X) (Q.cut Y) f E).1
  refine le_antisymm (A.triOn_le_of _ _ le_sup_right ?_) (sup_le
    (A.triOn_le_of _ _ ((h.box_cut X Y).lo_le.trans lo) ?_) lo)
  · intro i hi s t ht
    rw [eq i hi]
    exact sup_le_sup (A.tile_le_triOn P Q hi ht) le_rfl
  · intro i hi s t ht
    refine le_sup_left.trans ((eq i hi _ _).ge.trans ?_)
    exact A.tile_le_triOn _ _ hi ht

end MDS

namespace Generated
variable [Infinite ι]

/-- Cutting both charts projects the triangle. Generate on epochs disjoint
from the cuts so that each tile projects exactly. -/
theorem tri_cut (h : A.Generated) (hp : P.wire ≠ Q.wire)
    (f : Profile G) (X Y : MP G ι) :
    A.tri (P.cut X) (Q.cut Y) f =
      A.tri P Q f ⊔ (A.box (P.cut X) (Q.cut Y)).lo := by
  have he := (X.support.finite_toSet.union Y.support.finite_toSet).infinite_compl
  have hp' : (P.cut X).wire ≠ (Q.cut Y).wire := hp
  rw [← h.generate hp' f he, ← h.generate hp f he]
  apply h.mds.triOn_cut h.mobile hp
  intro i hi
  exact ⟨Finsupp.notMem_support_iff.mp (fun a => hi (.inl a)),
    Finsupp.notMem_support_iff.mp (fun a => hi (.inr a))⟩

theorem tri_cut_gap (h : A.Generated) (hp : P.wire ≠ Q.wire)
    (f : Profile G) (X Y : MP G ι) :
    (A.box (P.cut X) (Q.cut Y)).size (A.tri (P.cut X) (Q.cut Y) f) =
      (A.tri P Q f).gap (A.kernel P Q f X Y) := by
  rw [h.tri_cut hp, kernel, Ivl.size, ← Cut.gap_eq, Cut.gap, Cut.gap, ← inf_assoc, inf_idem]

end Generated
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

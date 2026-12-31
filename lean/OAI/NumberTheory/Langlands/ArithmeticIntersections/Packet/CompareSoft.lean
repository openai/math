module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.CompareSlot
public import OAI.NumberTheory.Langlands.SlotPeriod
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.SoftPassive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.IsScale.Le.AsymMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotMDS

/-!
# Compare slot soft prices on fresh seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι α : Type} {S : Space} {h : S.Gauge} {r : ℝ}

namespace Space.Gauge

private theorem step {I : Ivl S} {X D : Cut S} (hr : 0 ≤ r)
    (lo : h.Flat I.lo) (hd : h.Flat D) (hx : I.Has X) :
    |h.soft r r X - h.soft r r (D ⊓ X)| ≤ I.hi.gap (D ⊔ I.lo) * r := by
  let Y := (D ⊓ X) ⊔ I.lo
  have e : Y = X ⊓ (D ⊔ I.lo) := by
    rw [← inf_sup_assoc_of_le _ hx.1, inf_comm X]
  have a : dist X Y ≤ I.hi.gap (D ⊔ I.lo) := by
    rw [e, Cut.dist_eq_gap, Cut.gap_of_le inf_le_left, add_zero,
      Cut.gap_def, ← inf_assoc, inf_idem]
    exact Cut.gap_mono_left hx.2 _
  have b : h.soft r r (D ⊓ X) ≤ h.soft r r X := by
    simpa only [h.soft_flat hd, zero_add] using h.soft_inf_le hr hr D X
  have c : h.soft r r Y ≤ h.soft r r (D ⊓ X) := by
    simpa only [h.soft_flat lo, add_zero] using h.soft_sup_le hr hr (D ⊓ X) I.lo
  rw [abs_of_nonneg (sub_nonneg.mpr b), mul_comm]
  exact le_trans (sub_le_sub_left c _) ((le_abs_self _).trans
    ((h.soft_abs_sub hr hr le_rfl le_rfl X Y).trans (mul_le_mul_of_nonneg_left a hr)))

theorem soft_bound {I J : Ivl S} {X Y D : Cut S} (hr : 0 ≤ r)
    (fi : h.Flat I.lo) (fj : h.Flat J.lo) (hd : h.Flat D)
    (hx : I.Has X) (hy : J.Has Y) :
    |h.soft r r X - h.soft r r Y| ≤
      (I.hi.gap (D ⊔ I.lo) + dist (D ⊓ X) (D ⊓ Y) + J.hi.gap (D ⊔ J.lo)) * r := by
  rw [add_mul, add_mul]
  apply le_trans (abs_sub_le _ (h.soft r r (D ⊓ Y)) _)
  refine add_le_add ((abs_sub_le _ _ _).trans (add_le_add (step hr fi hd hx) ?_)) ?_
  · rw [mul_comm]
    exact h.soft_abs_sub hr hr le_rfl le_rfl ..
  · rw [abs_sub_comm]; exact step hr fj hd hy

end Space.Gauge

namespace Slots

variable [LinearOrder ι] [NoMinOrder ι] {A : Slots G ι S}
  {j : ι} {P Q : Chart G ι}

theorem Period.soft_borrow (hr : 0 ≤ r) (u : A.Period h j) (sep : P.wire ≠ Q.wire)
    (fp : P.Fresh j) (fq : Q.Fresh j) (X : MP G ι) :
    h.soft r r ((A.obj P).cyl (A.obj Q) (A.slot P X)) =
      h.soft r r (A.slot P X) * max Q.width 0 := by
  rw [← u.mds.rk_obj, mul_comm]
  have pq : A.Pair P Q := ⟨u.mds, u.mobile, sep⟩
  exact h.soft_cyl hr hr (u.split_obj fq) (A.bare_obj _) (u.flat_obj fp).2
    (u.mds.has_slot ..) pq.apart_obj.symm (pq.apart_obj_slot X 0).fst.symm.snd

namespace Compare

open Langlands

variable {l : Filter α} [l.NeBot] {z : TimeGroup G} {f : α → Profile G} {m : α → ℝ}
  {b : Band l z f m}

theorem soft_eq (c : A.Compare P Q b False)
    (hr : 0 ≤ r) (u : A.Period h j) (fd : ∀ a, h.Flat (c.D a))
    (fp : P.Fresh j) (fq : Q.Fresh j)
    (fl : ∀ a, (c.L a).Fresh j) (fr : ∀ a, (c.R a).Fresh j)
    (X : MP G ι) :
    h.soft r r (A.slot P X) = h.soft r r (A.slot Q (X.zoom z)) * scale z := by
  have e := c.deficiencyL.add0 (c.dist_slot (X := X) False.elim)
  apply ((e.add0 c.deficiencyR).mul_right0 hr).force
  filter_upwards [c.widthL, c.widthR, b.isScale.pos] with a L R ha
  have p := u.soft_borrow hr (Q := c.L a) c.sep fp (fl a) X
  have q := u.soft_borrow hr (Q := c.R a) c.sep.symm fq (fr a) (X.zoom z)
  rw [L, max_eq_left ha.le] at p
  rw [R, max_eq_left (mul_pos (scale_pos z) ha).le] at q
  rw [mul_assoc, ← p, ← q]
  exact Space.Gauge.soft_bound hr (u.flat_box fp (fl a)).1 (u.flat_box fq (fr a)).1 (fd a)
    ((u.mds.has_slot _ X).cyl _) ((u.mds.has_slot _ (X.zoom z)).cyl _)

end Compare
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

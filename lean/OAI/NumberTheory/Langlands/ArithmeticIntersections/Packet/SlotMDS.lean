module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.UnitMDS
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.SlotView
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutAxisRank

/-!
# Slot interpolation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

@[simp] lemma Cut.rk_copies {S : RankPP Mat} (K : Finset Key) (p : S.pred Mat.one) :
    (copies K p).rk = K.card * S.len p := by
  classical
  induction K using Finset.induction with
  | empty => simp [copies]
  | @insert k K hk ih =>
    have hd := (in_place_single k p).disjoint (le_axis.mp (copies_le K p)) (by simpa)
    have e : copies (insert k K) p = place (.single k) p ⊔ copies K p := Finset.sup_insert
    rw [e, rk_sup_of_disjoint hd, ih, rk_place, Finset.card_insert_of_notMem hk, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]

namespace Slots

variable {G ι : Type} [TopologicalSpace G] [MeasurableSpace G]

section
variable {S : PP Mat} (A : Slots G ι S) (P : Chart G ι) (f : MP G ι)

lemma unitSlot_le : A.unitSlot P f ≤ Cut.unit := (A.unitObj (P.cut f)).le

@[simp] lemma unitSlot_zero : A.unitSlot P 0 = (A.unitObj P).lo := by
  rw [unitSlot, Chart.cut_zero]

@[simp] lemma unitObj_hi : (A.unitObj P).hi = Cut.unit := rfl
@[simp] lemma bare_unitObj : (A.unitObj P).Bare := Cut.bare_unit

lemma unitSlot_cut (g) : A.unitSlot (P.cut f) g = A.unitSlot P (f + g) := by
  rw [unitSlot, Chart.cut_cut]; rfl
end

namespace MDS

open Langlands

variable [Group G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
variable {f g : MP G ι}

section
variable {S : RankPP Mat} {A : Slots G ι S} (h : A.MDS) (P : Chart G ι)
include h

lemma rk_atPack (p f) : (A.atPack p f).rk = min p.size f.mass := by
  rw [atPack, Cut.rk_copies, Pack.card_keys]
  exact h.len p f

lemma atPack_interp (p) : Interpolates (A.atPack p) p.size 1 where
  pos := zero_lt_one
  sup f g := by rw [atPack, h.sup, Cut.copies_sup]; rfl
  diff f g := by
    rw [one_mul]
    exact congrArg₂ _ (h.rk_atPack ..) (h.rk_atPack ..)

lemma slot_interp : Interpolates (A.slot P) P.width 1 :=
  (h.atPack_interp _).cut P.base

lemma unitSlot_interp : Interpolates (A.unitSlot P) P.width P.pack.size := by
  have t := (h.interp P.pack).cut P.base
  exact
    { pos := t.pos
      sup := fun f g => (congrArg (Cut.place _) (t.sup f g)).trans (Cut.place_sup ..)
      diff := fun f g => by
        change _ * (Cut.rk (Cut.place _ _) - Cut.rk (Cut.place _ _)) = _
        rw [Cut.rk_place, Cut.rk_place]
        exact t.diff _ _ }

lemma slot_sup (f g) : A.slot P (f ⊔ g) = A.slot P f ⊔ A.slot P g :=
  (h.slot_interp P).sup f g

lemma slot_mono : Monotone (A.slot P) := (h.slot_interp P).mono

lemma slot_inf (e : (f ⊔ g).mass ≤ P.width) :
    A.slot P (f ⊓ g) = A.slot P f ⊓ A.slot P g :=
  (h.slot_interp P).inf e

lemma has_slot (f) : (A.obj P).Has (A.slot P f) :=
  ⟨by rw [← A.slot_zero]; exact h.slot_mono P bot_le, A.slot_le ..⟩

lemma has_unitSlot (f) : (A.unitObj P).Has (A.unitSlot P f) :=
  ⟨by rw [← A.unitSlot_zero]; exact (h.unitSlot_interp P).mono bot_le, A.unitSlot_le ..⟩

lemma size_slot (f) :
    (A.obj P).size (A.slot P f) = min (max P.width 0) f.mass := by
  simpa only [Cut.rk_eq, Ivl.size, one_mul, A.slot_zero] using (h.slot_interp P).growth f

lemma size_unitSlot (f) :
    P.pack.size * (A.unitObj P).size (A.unitSlot P f) = min (max P.width 0) f.mass := by
  simpa only [Cut.rk_eq, Ivl.size, A.unitSlot_zero] using (h.unitSlot_interp P).growth f

end

private lemma clip (x y : ℝ) : x - min x y = max (x - y) 0 := by
  rcases le_total x y with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

variable {S : UnitPP ℝ} {A : Slots G ι S} (h : A.MDS) (P : Chart G ι)
include h

lemma rk_obj : (A.obj P).rk = max P.width 0 := by
  rw [Ivl.rk, obj_hi, obj_lo, Cut.rk_axis, Pack.card_keys, h.rk_atPack, ← Pack.size]
  exact clip ..

lemma rk_unitObj : P.pack.size * (A.unitObj P).rk = max P.width 0 := by
  rw [Ivl.rk,unitObj_hi,Cut.rk_unit,mul_sub,mul_one]
  change _ - _ * (Cut.place _ _).rk = _
  rw [Cut.rk_place,h.len]
  exact clip ..


lemma slot_full : A.slot P f = (A.obj P).hi ↔ P.width ≤ f.mass := by
  rw [← (h.has_slot P f).size_eq_rk, h.size_slot, h.rk_obj, min_eq_left_iff, max_le_iff]
  exact and_iff_left (MP.mass_nonneg _)

lemma unitSlot_full : A.unitSlot P f = (A.unitObj P).hi ↔ P.width ≤ f.mass := by
  rw [← (h.has_unitSlot P f).size_eq_rk, ← mul_right_inj' P.pack.size_pos.ne',
    h.size_unitSlot, h.rk_unitObj, min_eq_left_iff, max_le_iff]
  exact and_iff_left (MP.mass_nonneg _)

lemma obj_zero : (A.obj P).lo = (A.obj P).hi ↔ P.width ≤ 0 := by
  rw [← A.slot_zero,h.slot_full,MP.mass_zero]

lemma slot_add (he : Disjoint f g) : A.slot P (f + g) = A.slot P f ⊔ A.slot P g :=
  (h.slot_interp P).add he

lemma obj_quot (f) : (A.obj P).quot (A.slot P f) = A.obj (P.cut f) :=
  Ivl.ext ((h.has_slot P f).clamp_eq) rfl

end MDS
end Slots

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SlotSh
public import OAI.NumberTheory.BirchSwinnertonDyer.Sections
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen.Interpret
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Zigzag
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic

/-!
Lengths of sections at concentration. Adapted from `OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RawPrice`
to not assume RR, and basic length equalities even without WorksOn.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {C : Type*} [Category* C] [Abelian C]
variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable (L : LocalLen C)
variable {X : Sh I T C} {ps : List (Cut T)}

theorem len_cohom_slot (hr : QSlot.Regular X ps) (D k) :
    L.len (((RΓ (QSlot X ps)).obj D).homology k) =
    (L.slotStat (RΓ X)).betti ps D k :=
  L.iso (((hr.slot_rel.app D).homologyIso k).symm)

theorem len_sections_slot (hr : QSlot.Regular X ps) (D) :
    L.len ((Γ (QSlot X ps)).obj D) =
    (L.slotStat (RΓ X)).betti ps D 0 :=
  (L.iso (Γzero ..).symm).trans (L.len_cohom_slot hr D 0)


theorem len_sections (X : Sh I T C) (D) :
    L.len ((Γ X).obj D) = (L.slotStat (RΓ X)).betti [] D 0 :=
  L.len_sections_slot (QSlot.regular_nil X) D

theorem len_slot_of_concentrated (hr : QSlot.Regular X ps) {D}
    (hc : Concentrated (QSlot X ps) D) :
    L.len ((Γ (QSlot X ps)).obj D) =
    (L.slotStat (RΓ X)).euler ps D := by
  rw [SlotStat.euler_concentrated (q := 0) (fun k hk =>
    (L.len_cohom_slot hr D k).symm.trans (L.zero (hc.isZero k hk))), zpow_zero, one_mul]
  exact L.len_sections_slot hr D

theorem len_of_concentrated {D} (hc : Concentrated X D) :
    L.len ((Γ X).obj D) = (L.slotStat (RΓ X)).euler [] D :=
  L.len_slot_of_concentrated (QSlot.regular_nil X) hc

namespace WorksOn

variable {L} (h : L.WorksOn (RΓ X))
include h

theorem ok_cohom_slot (hr : QSlot.Regular X ps) (D k) :
    L.ok (((RΓ (QSlot X ps)).obj D).homology k) :=
  L.ok.prop_of_iso ((hr.slot_rel.app D).homologyIso k) (h ps D k)

theorem ok_slot (hr : QSlot.Regular X ps) (D) :
    L.ok ((Γ (QSlot X ps)).obj D) :=
  L.ok.prop_of_iso (Γzero ..) (h.ok_cohom_slot hr D 0)

theorem ok (D) : L.ok ((Γ X).obj D) :=
  h.ok_slot (QSlot.regular_nil X) D

end WorksOn
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LocalLen

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CartSq
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ShImpl.SlotShLocal


public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts

open QSlot
open scoped List Cut

variable {I T : Type*} [Finite I] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {W : Type} [AddCommGroup W] [PartialOrder W] {r : RayData I W T}
variable {X Y : Sh I T C} {ps : List (Cut T)} {p : Cut T} {d : T}
variable [LinearOrder I] {q : Cut T} {qs : List (Cut T)}

open BSD.P2 in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Regular.slot_rel (hp : Regular X ps) :
    DQRel (KSlot (RΓ X) ps) (RΓ (QSlot X ps)) := by
  exact ShImpl.slot_rel hp

open BSD.P2 in
theorem _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Regular.clean (hp : Regular X ps) :
    Clean (RΓ X) ps := by
  exact ShImpl.clean hp

lemma SlotAcyclic.qslot (hp : SlotAcyclic (RΓ X) ps) (hq : Regular X qs) :
    SlotAcyclic (RΓ (QSlot X qs)) ps := by
  exact ShImpl.qslot hp hq

lemma RayData.IsWeak.recovers (h : r.IsWeak X) :
    r.Recovers (RΓ X) := by
  exact ShImpl.recovers h

namespace RayData.IsSheaf

variable [IsOrderedAddMonoid W] [IsDirectedOrder W]
variable [HasColimitsOfShape (Cut W) C] [HasExactColimitsOfShape (Cut W) C]
variable (h : r.IsSheaf X)
include h

theorem regular_iff :
    Regular X ps ↔ Clean (RΓ X) ps := by
  exact ShImpl.regular_iff h

theorem regular (hp : Clean (RΓ X) ps) : Regular X ps :=
  h.regular_iff.mpr hp


theorem reg (hp : SlotNonneg (RΓ X) [p]) : Reg X p := by
  exact ShImpl.reg h hp

theorem reg_qslot (hp : Regular X ps) (hq : SlotNonneg (RΓ X) (q :: ps)) :
    Reg (QSlot X ps) q := by
  exact ShImpl.reg_qslot h hp hq

theorem killed_qslot_iff (hp : Regular X ps) :
    Killed (QSlot X ps) q ↔ IsGuard (RΓ X) ps q := by
  exact ShImpl.killed_qslot_iff h hp

theorem killed_qslot (hp : Regular X ps) (hg : IsGuard (RΓ X) ps q) :
    Killed (QSlot X ps) q :=
  (h.killed_qslot_iff hp).mpr hg

/-- A guard on a regular list is a guard on every larger list. -/
theorem guard_slot (hp : Regular X ps) (hg : IsGuard (RΓ X) ps q) (hs : ps <+~ qs) :
    IsGuard (RΓ X) qs q := by
  exact ShImpl.guard_slot h hp hg hs

theorem cartSq (hp : SlotNonneg (RΓ X) [p,q]) : CartSq X p q := by
  exact ShImpl.cartSq h hp

theorem cocartSq (hp : SlotAcyclic (RΓ X) [p,q]) : CoCartSq X p q := by
  exact ShImpl.cocartSq h hp

/-- Acyclicity after adding a cut means invertibility there on the regular quotient. -/
theorem iso_qslot_iff (hp : Regular X ps) :
    (∀ d, IsIso (inc (QSlot X ps) q d)) ↔ SlotAcyclic (RΓ X) (q :: ps) := by
  exact ShImpl.iso_qslot_iff h hp

theorem zero_qslot_iff (hp : Regular X ps) :
    IsZero (QSlot X ps) ↔ SlotAcyclic (RΓ X) ps := by
  exact ShImpl.zero_qslot_iff h hp

end RayData.IsSheaf
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

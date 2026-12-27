module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.CRT
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.TowerEndDefs
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Unit

/-!
# Helper lemmas for detecting maps by slot restrictions

* Invertible increase descends along any restriction.
* Zero cut imposed means zero.
* Joint detection by slot restrictions to pieces, given regularity.
  Also after any left-exact functor.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot
open _root_.CategoryTheory CategoryTheory Limits
open scoped Cut

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C]
variable {F : T ⥤ C} {p q r : Cut T} {ps qs : List (Cut T)}

omit [Abelian C] in
private lemma iso_inc_iff :
    (∀ t, IsIso (inc F q t)) ↔ ((Sat.id F).relax q.2).IsInvertible :=
  by rw [Sat.IsInvertible.iff_asNat', NatTrans.isIso_iff_isIso_app]; rfl

lemma Restr.iso_inc (h : Restr F ps qs) (hi : ∀ t, IsIso (inc (QSlot F ps) q t)) :
    ∀ t, IsIso (inc (QSlot F qs) q t) := by
  rw [iso_inc_iff] at hi ⊢
  exact hi.transfer _ (res_isQuotient h) (res_isQuotient h)
    fun _ _ _ => (NatTrans.naturality _ _).symm

lemma isZero_of_killed_zero (h : Killed F 0) : IsZero F := by
  rw [IsZero.iff_id_eq_zero]
  ext t
  rw [NatTrans.id_app, ← F.map_id]
  exact h.eq_zero _ (add_zero t).le

lemma res_head {p q} (h : Restr F (p::ps) (q::ps)) (hle : q ≤ p) :
    res F (p::ps) (q::ps) h = shrink (QSlot F ps) hle := by
  have hm : Restr F ps (p::ps) := killed_of_subset _ (List.subset_cons_of_subset _ (fun _ => id))
  rw [← cancel_epi (res _ _ _ hm),res_comp,res_cons_pi,res_cons_pi]
  exact (π_res ..).symm

variable {D : Type*} [Category* D] (L : (T ⥤ C) ⥤ D) [PreservesFiniteLimits L]

lemma ext_pair (h : p+q=r) (hr : Reg (QSlot F (p::ps)) q)
    {M : D} {a b : M ⟶ L.obj (QSlot F (r::ps))}
    (hp : Restr F (r::ps) (p::ps)) (hq : Restr F (r::ps) (q::ps))
    (ep : a ≫ L.map (res _ _ _ hp) = b ≫ L.map (res _ _ _ hp))
    (eq : a ≫ L.map (res _ _ _ hq) = b ≫ L.map (res _ _ _ hq)) :
    a = b := by
  subst r
  rw [res_head hp le_self_add] at ep
  rw [res_head hq le_add_self] at eq
  exact (L.map_isPullback (isPullback_shrink (QSlot F ps) hr)).hom_ext ep eq

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot

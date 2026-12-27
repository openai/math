module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel.Clock

/-! # Removing invertible fees on transactions -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel
open _root_.CategoryTheory CategoryTheory Limits P2 P3 P4 SharedCat Haul
open scoped SharedCat.Cut

open QSlot

section
variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] {X Y : T ⥤ C} {p : Cut T}

def reclaim (f : Sat X Y p.val) (u : UnitCut Y p) : Sat X Y 0 :=
  (f.comp u.sat.inverse).relax (add_neg_cancel _).le

lemma reclaim_eq (f : Sat X Y p.val) (u : UnitCut Y p) :
    (reclaim f u).relax p.2 = f := by
  ext a b h : 1
  have e : b + -p.val ≤ b := add_le_of_nonpos_right (neg_nonpos.mpr p.2)
  rw [Sat.relax_app,reclaim,Sat.relax_app,Sat.comp_app _ _ h e]
  have hz := u.sat.app_inverse (le_refl (b + p.val))
    (by simp : b + p.val + -p.val ≤ b)
  rw [Sat.relax_app, Sat.id_app, Sat.pre] at hz
  rw [hz]
  simp

end

section
variable {I J : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {F : C ⥤ D} {τ : TMap T U}
variable {X X' X'' : Sh I T C} {Y Y' Y'' : Sh J U D}
variable {B : Txn F τ X Y} {B' : Txn F τ X' Y'} {B'' : Txn F τ X'' Y''}
variable {f : Sat X X' 0} {g : Sat Y Y' 0}

lemma rel_seq {f' : Sat X' X'' 0} {g' : Sat Y' Y'' 0}
    (h : B.Rel B' f g) (h' : B'.Rel B'' f' g') :
    B.Rel B'' (seq f f') (seq g g') :=
  (h.comp h').relax _ _ (.zero _)

lemma rel_unrelax (p : Cut T)
    (h : B.Rel B' (f.relax p.2) (g.relax (τ.cut p).2))
    (u : UnitCut Y' (τ.cut p)) :
    B.Rel B' f g := by
  refine ⟨.zero _,fun a b e => ?_⟩
  let i : b ⟶ b+p.val := homOfLE (le_add_of_nonneg_right p.2)
  let j := homOfLE (τ.monotone i.le)
  have : IsIso ((Γ Y').map j) := (u.map (sections J D)).map_iso j (τ.add ..).symm
  rw [← cancel_mono ((Γ Y').map j),Category.assoc,Category.assoc,← B'.naturality i.le,
    ← F.map_comp_assoc,f.Γ.post,g.Γ.post]
  exact h.comm _ _ (add_le_add_left (by simpa using e) _)
end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Windfall.Wheel

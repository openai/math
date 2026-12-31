module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Isogeny
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Operations on isogenies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac


namespace Isogeny

variable {R : Arith} (u v : R.Isogeny)

@[simp] theorem gen_hom : u.gen.hom = u.hom := rfl
@[simp] theorem gen_inv : u.gen.inv = u.inv := rfl
@[simp] theorem map_f : u.src.map u.tgt u.f = u.hom := rfl

theorem integral : u.src.Integral u.tgt u.hom := ⟨u.f, rfl⟩

@[simp] theorem hom_inv : u.hom ≫ₐ u.inv = aid _ := u.gen.hom_inv
@[simp] theorem inv_hom : u.inv ≫ₐ u.hom = aid _ := u.gen.inv_hom
@[simp] theorem hom_inv_seq {X : R.G} (f : Mor u.src.gen X) : u.hom ≫ₐ u.inv ≫ₐ f = f :=
  u.gen.hom_inv_seq f
@[simp] theorem inv_hom_seq {X : R.G} (f : Mor u.tgt.gen X) : u.inv ≫ₐ u.hom ≫ₐ f = f :=
  u.gen.inv_hom_seq f

theorem inv_eq {f : Mor u.tgt.gen u.src.gen} (h : u.hom ≫ₐ f = aid _) :
    u.inv = f :=
  u.hom_iso.cancel_left.mp (u.hom_inv.trans h.symm)

/-- Identity isogeny. -/
@[implicit_reducible] def identity (B : R.Bundle) : R.Isogeny :=
  ⟨B, B, aid _, by rw [Bundle.map_aid]; exact (IsoA.refl _).hom_isIso⟩

theorem identity_hom (B : R.Bundle) :
    (identity B).hom = (aid B.gen) := B.map_aid

theorem identity_inv (B : R.Bundle) :
    (identity B).inv = (aid B.gen) :=
  inv_eq _ (by rw [identity_hom]; exact Mor.aid_seq _)

/-- Tensor product. -/
@[implicit_reducible] def tensor : R.Isogeny where
  src := u.src.tensor v.src
  tgt := u.tgt.tensor v.tgt
  f := u.f ⊗ₐ v.f
  iso := by rw [Bundle.map_tensor]; exact (u.gen.tensor v.gen).hom_isIso

@[simp] theorem tensor_src : (u.tensor v).src = u.src.tensor v.src := rfl
@[simp] theorem tensor_tgt : (u.tensor v).tgt = u.tgt.tensor v.tgt := rfl
theorem tensor_f : (u.tensor v).f = u.f ⊗ₐ v.f := rfl

@[simp] theorem tensor_hom : (u.tensor v).hom = u.hom ⊗ₐ v.hom := Bundle.map_tensor ..

@[simp] theorem tensor_inv : (u.tensor v).inv = u.inv ⊗ₐ v.inv :=
  inv_eq _ (by rw [tensor_hom]; exact (u.gen.tensor v.gen).hom_inv)

@[simp] theorem tensor_rank : (u.tensor v).rank = u.rank * v.rank := R.rank_tensor ..

/-- Adjoining a spectator (on the right). -/
@[implicit_reducible] def withRight (B : R.Bundle) := u.tensor (identity B)

/-- Adjoining a spectator (on the left). -/
@[implicit_reducible] def withLeft (B : R.Bundle) := (identity B).tensor u

variable (B : R.Bundle)

@[simp] theorem withRight_src : (u.withRight B).src = u.src.tensor B := rfl
@[simp] theorem withRight_tgt : (u.withRight B).tgt = u.tgt.tensor B := rfl
@[simp] theorem withLeft_src : (u.withLeft B).src = B.tensor u.src := rfl
@[simp] theorem withLeft_tgt : (u.withLeft B).tgt = B.tensor u.tgt := rfl

theorem withRight_f : (u.withRight B).f = u.f ▷ₐ B.obj := rfl
theorem withLeft_f : (u.withLeft B).f = B.obj ◁ₐ u.f := rfl
theorem withRight_hom : (u.withRight B).hom = u.hom ▷ₐ B.gen := by
  unfold withRight; rw [tensor_hom, identity_hom]
theorem withLeft_hom : (u.withLeft B).hom = B.gen ◁ₐ u.hom := by
  unfold withLeft; rw [tensor_hom, identity_hom]
theorem withRight_inv : (u.withRight B).inv = u.inv ▷ₐ B.gen := by
  unfold withRight; rw [tensor_inv, identity_inv]
theorem withLeft_inv : (u.withLeft B).inv = B.gen ◁ₐ u.inv := by
  unfold withLeft; rw [tensor_inv, identity_inv]

@[simp] theorem withRight_rank : (u.withRight B).rank = u.rank * B.rank := tensor_rank ..
@[simp] theorem withLeft_rank : (u.withLeft B).rank = B.rank * u.rank := tensor_rank ..

/-- Composition through an intermediate bundle isomorphism `e`. -/
@[implicit_reducible] def paste (e : IsoA u.tgt.obj v.src.obj) : R.Isogeny where
  src := u.src
  tgt := v.tgt
  f := u.f ≫ₐ e.hom ≫ₐ v.f
  iso := by
    rw [Bundle.map_seq _ u.tgt, Bundle.map_seq _ v.src]
    exact (u.gen.trans ((u.tgt.mapIso v.src e).trans v.gen)).hom_isIso

variable (e : IsoA u.tgt.obj v.src.obj)

@[simp] theorem paste_src : (u.paste v e).src = u.src := rfl
@[simp] theorem paste_tgt : (u.paste v e).tgt = v.tgt := rfl
theorem paste_f : (u.paste v e).f = u.f ≫ₐ e.hom ≫ₐ v.f := rfl

theorem paste_hom : (u.paste v e).hom = u.hom ≫ₐ u.tgt.map v.src e.hom ≫ₐ v.hom := by
  unfold hom
  rw [← Bundle.map_seq, ← Bundle.map_seq]; rfl
theorem paste_inv : (u.paste v e).inv = v.inv ≫ₐ v.src.map u.tgt e.inv ≫ₐ u.inv := by
  apply inv_eq
  rw [paste_hom, ← Mor.seq_assoc v.inv]
  exact (u.gen.trans ((u.tgt.mapIso v.src e).trans v.gen)).hom_inv

theorem compare_iff :
    u.Compare v ↔ (u.tgt.tensor v.src).Integral (u.src.tensor v.tgt) (u.inv ⊗ₐ v.hom) := by
  have h := (u.gen.tensor (IsoA.refl v.tgt.gen)).hom_isIso
  change Mor.IsIso (u.hom ▷ₐ v.tgt.gen) at h
  apply exists_congr
  intro a
  conv => lhs; rw [← (u.tgt.tensor v.src).map_inj (u.tgt.tensor v.tgt),
    Bundle.map_seq _ (u.src.tensor v.tgt), Bundle.map_tensor, Bundle.map_tensor, map_f,
    Bundle.map_aid, Bundle.map_aid, map_f]
  conv => rhs; rw [← h.cancel_right, tMap_seq_tMap, inv_hom, Mor.seq_aid]

end Isogeny
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

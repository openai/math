module

public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.SquareTensor

/-!
# Changing a vertical edge of a transport square by natural isomorphism
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι}
  {L L' : ∀ j, AddFun (C (ρ j)) (D j)} {R R' : AddFun C' D'}
  {T : Transport C C'} {B : Transport D D'}

private theorem mIH {X Y : ∀ j, (D j).Obj} (h : B.adm X) (k : B.adm Y)
    (e : ∀ j, X j ≅ₒ Y j) :
    (B.mapIso h k e).hom = B.map h k (fun j => (e j).hom) := rfl

def changeLeft (σ : Square ρ L R T B) (e : ∀ j, (L j).NatIso (L' j)) : Square ρ L' R T B where
  adm h := B.adm_iso (σ.adm h) (fun j => (e j).app _)
  app h := (σ.app h).trans (B.mapIso _ _ (fun j => (e j).app _))
  naturality h k f := by
    rw [Iso.trans_hom, Iso.trans_hom, Hom.assoc, σ.naturality, ← Hom.assoc,
      ← Hom.assoc (B.map ..), mIH, mIH, ← B.map_comp, ← B.map_comp]
    simp only [(e _).naturality]

def changeRight (σ : Square ρ L R T B) (d : R.NatIso R') : Square ρ L R' T B where
  adm h := σ.adm h
  app h := (d.symm.app _).trans (σ.app h)
  naturality h k f := by
    rw [Iso.trans_hom, Iso.trans_hom, Hom.assoc, d.symm.naturality, ← Hom.assoc,
      σ.naturality]
    rfl

variable (σ : Square ρ L R T B)
variable (e : ∀ j, (L j).NatIso (L' j)) (d : R.NatIso R')
variable {X : ∀ i, (C i).Obj} {x : C'.Obj} {Y : ∀ j, (D j).Obj} {y : D'.Obj}
  {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y}
  {t : T.Link X x} {b : B.Link Y y}

private theorem compat_iff_comm :
    σ.Compat l r t b ↔
      b.iso.hom ∘ₒ B.map (σ.adm t.adm) b.adm (fun j => (l j).iso.hom) ∘ₒ
      (σ.app t.adm).hom = r.iso.hom ∘ₒ R.map t.iso.hom :=
  ⟨Compat.comm, fun h => ⟨h⟩⟩

theorem compat_changeLeft_iff {l' : ∀ j, (L' j).Link (X (ρ j)) (Y j)} :
    (σ.changeLeft e).Compat l' r t b ↔ σ.Compat (fun j => (l' j).pull (e j)) r t b := by
  rw [compat_iff_comm, compat_iff_comm]
  unfold changeLeft
  dsimp only
  rw [Iso.trans_hom, mIH, ← Hom.assoc (B.map ..), ← B.map_comp]
  rfl

theorem compat_changeRight_iff {r' : R'.Link x y} :
    (σ.changeRight d).Compat l r' t b ↔ σ.Compat l (r'.pull d) t b := by
  rw [compat_iff_comm, compat_iff_comm]
  rw [← Hom.cancel_right (d.app (T.obj t.adm)).surjective]
  unfold changeRight
  dsimp
  have a := congrArg Iso.hom (Iso.trans_symm (d.app (T.obj t.adm)))
  rw [Iso.trans_hom, Iso.refl_hom] at a
  simp only [Hom.assoc, Iso.trans_hom, a, Hom.comp_id, ← d.naturality]
  rfl

variable {σ}

theorem Compat.changeLeft (h : σ.Compat l r t b) :
    (σ.changeLeft e).Compat (fun j => (l j).pull (e j).symm) r t b := by
  simpa only [compat_changeLeft_iff, AddFun.Link.symm_pull] using h

theorem Compat.changeRight (h : σ.Compat l r t b) :
    (σ.changeRight d).Compat l (r.pull d.symm) t b := by
  simpa only [compat_changeRight_iff, AddFun.Link.symm_pull] using h

variable {e d}
variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [C'.Tensor] [D'.Tensor]
  [∀ j, (L j).Monoidal] [R.Monoidal] [T.Monoidal] [B.Monoidal]

theorem IsMonoidal.changeLeft (h : σ.IsMonoidal)
    [∀ j, (L' j).Monoidal] (he : ∀ j, (e j).IsMonoidal) :
    (σ.changeLeft e).IsMonoidal where
  unit := by
    simp only [compat_changeLeft_iff, AddFun.unit_pull (he _)]
    exact h.unit
  tens p q := by
    rw [compat_changeLeft_iff] at p q ⊢
    simp only [AddFun.Link.tens_pull _ _ (he _)]
    exact h.tens p q

theorem IsMonoidal.changeRight (h : σ.IsMonoidal)
    [R'.Monoidal] (hd : d.IsMonoidal) :
    (σ.changeRight d).IsMonoidal where
  unit := by rw [compat_changeRight_iff, AddFun.unit_pull hd]; exact h.unit
  tens p q := by
    rw [compat_changeRight_iff] at p q ⊢
    rw [AddFun.Link.tens_pull _ _ hd]
    exact h.tens p q

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square

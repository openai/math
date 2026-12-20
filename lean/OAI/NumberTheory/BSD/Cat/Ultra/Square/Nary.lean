module
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal
public import OAI.NumberTheory.BSD.Cat.NaryLink

/-!
Square compatibility of links is stable under finite tensor products.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square.IsMonoidal
open Obj

private theorem succ {C D : Stage} [C.Tensor] [D.Tensor]
    {F : AddFun C D} [F.Monoidal] {n : ℕ}
    {X : Fin (n+1) → C.Obj} {x : Fin (n+1) → D.Obj}
    (l : ∀ i, F.Link (X i) (x i)) :
    AddFun.Link.fold l = (l 0).tens (.fold fun i => l i.succ) := by
  apply AddFun.Link.ext
  apply Iso.ext_hom
  let f := Hom.fold (fun i : Fin n => (l i.succ).iso.hom)
  let g := (F.foldIso (fun i : Fin n => X i.succ)).hom
  let t := (F.tensIso (X 0) (Obj.fold fun i : Fin n => X i.succ)).hom
  let a := (l 0).iso.hom
  change (a ⊗ₕ f) ∘ₒ ((F.obj (X 0)).id ⊗ₕ g) ∘ₒ t = (a ⊗ₕ (f ∘ₒ g)) ∘ₒ t
  rw [Hom.tens_comp_tens_assoc, Hom.comp_id]

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
variable {T : Transport C C'} {B : Transport D D'} {σ : Square ρ L R T B}
variable [∀ i, (C i).Tensor] [∀ j, (D j).Tensor] [C'.Tensor] [D'.Tensor]
variable [∀ j, (L j).Monoidal] [R.Monoidal] [T.Monoidal] [B.Monoidal]

section
variable {n : ℕ}
variable {X : Fin n → ∀ i, (C i).Obj} {x : Fin n → C'.Obj}
variable {Y : Fin n → ∀ j, (D j).Obj} {y : Fin n → D'.Obj}
variable {l : ∀ a j, (L j).Link (X a (ρ j)) (Y a j)} {r : ∀ a, R.Link (x a) (y a)}
variable {t : ∀ a, T.Link (X a) (x a)} {b : ∀ a, B.Link (Y a) (y a)}

theorem fold (m : σ.IsMonoidal) (h : ∀ a, σ.Compat (l a) (r a) (t a) (b a)) :
    σ.Compat (fun j => .fold fun a => l a j) (.fold r) (.fold t) (.fold b) := by
  induction n with
  | zero => exact m.unit
  | succ n ih =>
    simp only [succ]
    exact m.tens (h 0) (ih (fun a => h a.succ))

theorem pack (m : σ.IsMonoidal) (h : ∀ a, σ.Compat (l a) (r a) (t a) (b a)) :
    σ.Compat (fun j => .pack fun a => l a j) (.pack r) (.pack t) (.pack b) :=
  (m.fold h).of_surjective
    (Link.rel_packFoldIso t).hom (Link.rel_packFoldIso b).hom
    (fun j => (AddFun.Link.rel_packFoldIso (fun a => l a j)).hom)
    (AddFun.Link.rel_packFoldIso r).hom
    (packFoldIso _).surjective

end

variable {α : Type*} [Finite α]
variable {X : α → ∀ i, (C i).Obj} {x : α → C'.Obj}
variable {Y : α → ∀ j, (D j).Obj} {y : α → D'.Obj}
variable {l : ∀ a j, (L j).Link (X a (ρ j)) (Y a j)} {r : ∀ a, R.Link (x a) (y a)}
variable {t : ∀ a, T.Link (X a) (x a)} {b : ∀ a, B.Link (Y a) (y a)}

theorem tensor (m : σ.IsMonoidal) (h : ∀ a, σ.Compat (l a) (r a) (t a) (b a)) :
    σ.Compat (fun j => .tensor fun a => l a j) (.tensor r) (.tensor t) (.tensor b) :=
  m.pack fun a => h (BSD.Cat.enumFin α a)

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square.IsMonoidal

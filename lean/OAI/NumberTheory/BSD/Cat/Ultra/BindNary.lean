module
public import OAI.NumberTheory.BSD.Cat.Ultra.Bind

/-! Compatibility of n-ary link operations with composition of transports. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Composes.IsMonoidal
open Obj

variable {ι : Type*} {κ : Type*} {τ : ι → Type*} {C : κ → Stage} {D : ι → Stage} {E : Stage}
variable {P : Transport D E} {ρ : ∀ i, τ i → κ}
  {Q : ∀ i, Transport (fun j => C (ρ i j)) (D i)}
  {R : Transport C E} {A : P.Composes ρ Q R}
variable [∀ k, (C k).Tensor] [∀ i, (D i).Tensor] [E.Tensor]
variable [P.Monoidal] [∀ i, (Q i).Monoidal] [R.Monoidal]
variable (h : A.IsMonoidal)
include h

section
variable {n : ℕ}
variable {X : Fin n → ∀ k, (C k).Obj} {Y : Fin n → ∀ i, (D i).Obj} {x : Fin n → E.Obj}
variable (l : ∀ a i, (Q i).Link (fun j => X a (ρ i j)) (Y a i))
variable (b : ∀ a, P.Link (Y a) (x a))

theorem link_fold :
    A.link (X := fun k => .fold (fun a => X a k))
      (fun i => .fold fun a => l a i) (.fold b) =
      .fold (fun a => A.link (l a) (b a)) := by
  induction n with
  | zero => exact h.link_unit
  | succ n ih =>
    refine Eq.trans (h.link_tens (X := X 0)
      (X' := fun k => .fold (fun a => X a.succ k)) (l 0) (b 0)
      (fun i => .fold fun a => l a.succ i) (.fold fun a => b a.succ)) ?_
    rw [ih]
    rfl

theorem link_pack :
    A.link (X := fun k => .pack (fun a => X a k))
      (fun i => .pack fun a => l a i) (.pack b) =
      .pack (fun a => A.link (l a) (b a)) := by
  have r := A.relIso (f := fun k => packFoldIso (fun a => X a k))
    (fun i => Link.rel_packFoldIso (fun a => l a i)) (Link.rel_packFoldIso b)
  rw [h.link_fold] at r
  exact Link.eq_of_epi r.hom (Link.rel_packFoldIso _).hom (packFoldIso _).surjective

end

variable {α : Type*} [Finite α]
variable {X : α → ∀ k, (C k).Obj} {Y : α → ∀ i, (D i).Obj} {x : α → E.Obj}
variable (l : ∀ a i, (Q i).Link (fun j => X a (ρ i j)) (Y a i))
variable (b : ∀ a, P.Link (Y a) (x a))

theorem link_tensor :
    A.link (X := fun k => .tensor (fun a => X a k))
      (fun i => .tensor fun a => l a i) (.tensor b) =
      .tensor (fun a => A.link (l a) (b a)) :=
  h.link_pack (fun a => l (BSD.Cat.enumFin α a)) (fun a => b (BSD.Cat.enumFin α a))

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Composes.IsMonoidal

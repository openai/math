module

public import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Scaling linear comparisons through widths

For the solution-space width law in our reconstruction analogue
of Paper 9 TP. Elementary multiplicity bookkeeping in comparisons which
must intertwine an endomorphism.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

variable {R : Type} [Ring R]

/-- A module with one endomorphism to track. -/
structure Arm (R : Type) [Ring R] where
  X : Type
  [add : AddCommGroup X]
  [modu : Module R X]
  turn : X →ₗ[R] X

namespace Arm

attribute [instance] add modu

def of {X : Type} [AddCommGroup X] [Module R X] (f : X →ₗ[R] X) : Arm R where
  X := X
  turn := f

def prod (A B : Arm R) : Arm R := of (A.turn.prodMap B.turn)

def copies (A : Arm R) (n : ℕ) : Arm R :=
  of (LinearMap.piMap fun _ : Fin n => A.turn)

def Turns (A B : Arm R) : Prop :=
  ∃ e : A.X ≃ₗ[R] B.X, ∀ x, e (A.turn x) = B.turn (e x)

variable {A B C D : Arm R}

lemma Turns.refl (A : Arm R) : A.Turns A :=
  ⟨.refl _ _, fun _ => rfl⟩

lemma Turns.symm (h : A.Turns B) : B.Turns A := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun x => e.injective ?_⟩
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

lemma Turns.trans (h : A.Turns B) (h' : B.Turns C) : A.Turns C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun x => ?_⟩
  rw [LinearEquiv.trans_apply, he, hf]
  rfl

lemma Turns.prod (h : A.Turns B) (k : C.Turns D) : (A.prod C).Turns (B.prod D) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨e.prodCongr f, fun _ => Prod.ext (he _) (hf _)⟩

lemma Turns.copies (h : A.Turns B) (n : ℕ) : (A.copies n).Turns (B.copies n) := by
  obtain ⟨e, he⟩ := h
  exact ⟨LinearEquiv.piCongrRight (fun _ => e), fun _ => funext fun _ => he _⟩

lemma one (A : Arm R) : (A.copies 1).Turns A :=
  ⟨LinearEquiv.funUnique _ _ _, fun _ => rfl⟩

lemma two (A : Arm R) : (A.copies 2).Turns (A.prod A) :=
  ⟨LinearEquiv.finTwoArrow _ _, fun _ => rfl⟩

lemma succ (A : Arm R) (n : ℕ) :
    (A.copies (n + 1)).Turns (A.prod (A.copies n)) :=
  ⟨(LinearEquiv.piCongrLeft' R (fun _ => A.X) (finSuccEquiv n)).trans
    (LinearEquiv.piOptionEquivProd _), fun _ => rfl⟩

lemma mul (A : Arm R) (m n : ℕ) :
    (A.copies (m * n)).Turns ((A.copies n).copies m) :=
  ⟨(LinearEquiv.piCongrLeft' R (fun _ => A.X)
    (((Equiv.sigmaEquivProd (Fin m) (Fin n)).trans finProdFinEquiv).symm)).trans
      (LinearEquiv.piCurry R (fun _ _ => A.X)), fun _ => rfl⟩

/-- Absorb a common-width cutting into the external multiplicities. -/
lemma recut {q p i j : ℕ}
    (h : A.Turns (B.copies i))
    (k : C.Turns (D.copies j))
    (e : (B.copies (q * i)).Turns (D.copies (p * j))) :
    (A.copies q).Turns (C.copies p) :=
  (h.copies q).trans ((B.mul q i).symm.trans (e.trans
    ((D.mul p j).trans (k.symm.copies p))))

private lemma cancel_right
    (e : (A.X × C.X) ≃ₗ[R] (B.X × C.X))
    (he : ∀ x, e ((A.prod C).turn x) = (B.prod C).turn (e x))
    (h : ∀ z, e (0, z) = (0, z)) :
    A.Turns B := by
  -- First component doesn't see the right summand.
  let f : A.X →ₗ[R] B.X :=
    (LinearMap.fst ..).comp (e.toLinearMap.comp (LinearMap.inl ..))
  have fst (x : A.X) (z : C.X) : (e (x, z)).1 = f x := by
    have : (x, z) = ((x, 0) : A.X × C.X) + (0, z) := by simp
    rw [this, map_add, h, Prod.fst_add]
    exact add_zero _
  have hf : Function.Bijective f := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      have heq : (x, 0) = (0, (e (x, 0)).2) := by
        apply e.injective
        rw [h]
        exact Prod.ext hx rfl
      exact congrArg Prod.fst heq
    · intro y
      obtain ⟨⟨x, z⟩, hy⟩ := e.surjective (y, 0)
      exact ⟨x, (fst x z).symm.trans (congrArg Prod.fst hy)⟩
  refine ⟨.ofBijective f hf, fun x => (fst (A.turn x) (C.turn 0)).symm.trans ?_⟩
  exact congrArg Prod.fst (he (x, 0))

set_option backward.isDefEq.respectTransparency.types false in
/-- Cancel a common summand if the injection of that summand agrees *literally*. -/
lemma cancel
    (e : (A.X × C.X) ≃ₗ[R] D.X)
    (f : (B.X × C.X) ≃ₗ[R] D.X)
    (he : ∀ x, e ((A.prod C).turn x) = D.turn (e x))
    (hf : ∀ x, f ((B.prod C).turn x) = D.turn (f x))
    (h : ∀ z, e (0, z) = f (0, z)) :
    A.Turns B := by
  apply cancel_right (e.trans f.symm)
  · intro x
    apply f.injective
    simp only [LinearEquiv.trans_apply, f.apply_symm_apply, he, hf]
  · intro z
    rw [LinearEquiv.trans_apply, h, f.symm_apply_apply]

end Arm

end OAI.NumberTheory.Langlands.BlochKato.TP.Pendulum

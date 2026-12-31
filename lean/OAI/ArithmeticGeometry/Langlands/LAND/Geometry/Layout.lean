module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Pad

/-!
# Layouts of letter slots
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

open NumberTheory.Langlands

open Equiv (Perm)

variable {I J K V : Type}

def permute (p : I ≃ J) : (I → V) ≃ (J → V) := Equiv.arrowCongr p (.refl _)

@[simp] theorem permute_apply (p : I ≃ J) (x : I → V) (i : I) :
    permute p x (p i) = x i := by simp [permute]

theorem permute_at (p : I ≃ J) (x : I → V) (j : J) :
    permute p x j = x (p.symm j) := rfl

@[simp] theorem permute_refl :
    permute (V := V) (.refl I) = .refl _ := rfl

theorem permute_trans (p : I ≃ J) (q : J ≃ K) :
    permute (V := V) (p.trans q) = (permute p).trans (permute q) := rfl

variable (d : I ⊕ J ≃ K)

def weave : (I → V) × (J → V) ≃ (K → V) :=
  (Equiv.sumArrowEquivProdArrow ..).symm.trans (permute d)

@[simp] theorem weave_inl (x : (I → V) × (J → V)) (i : I) :
    weave d x (d (.inl i)) = x.1 i := permute_apply d _ _
@[simp] theorem weave_inr (x : (I → V) × (J → V)) (j : J) :
    weave d x (d (.inr j)) = x.2 j := permute_apply d _ _

@[simp] theorem weave_fst (w : K → V) (i : I) :
    ((weave d).symm w).1 i = w (d (.inl i)) := rfl
@[simp] theorem weave_snd (w : K → V) (j : J) :
    ((weave d).symm w).2 j = w (d (.inr j)) := rfl

variable {I' : Type} (d' : I' ⊕ J ≃ K) (p : I ≃ I')

def route : Perm K := d.symm.trans ((p.sumCongr (.refl J)).trans d')

@[simp] theorem route_inl (i : I) :
    route d d' p (d (.inl i)) = d' (.inl (p i)) := by simp [route]
@[simp] theorem route_inr (j : J) :
    route d d' p (d (.inr j)) = d' (.inr j) := by simp [route]

theorem route_weave (x : I → V) (y : J → V) :
    permute (route d d' p) (weave d (x,y)) = weave d' (permute p x,y) := by
  funext k
  obtain ⟨k,rfl⟩ := (route d d' p).surjective k
  rw [permute_apply]
  obtain ⟨i|j,rfl⟩ := d.surjective k <;> simp

def tag (a b : V) : K → V := weave d (fun _ => a, fun _ => b)

@[simp] theorem route_tag (a b : V) :
    permute (route d d' p) (tag d a b) = tag d' a b :=
  route_weave ..

@[simp] theorem tag_inl (a b : V) (i : I) : tag d a b (d (.inl i)) = a := weave_inl ..
@[simp] theorem tag_inr (a b : V) (j : J) : tag d a b (d (.inr j)) = b := weave_inr ..

variable [Finite I] [Finite J] [Finite K] [Finite I']

omit [Finite K] in
include d d' in
theorem layout_eqSize : Nonempty (I ≃ I') := by
  have h := Nat.card_congr (d.trans d'.symm)
  rw [Nat.card_sum, Nat.card_sum] at h
  exact Finite.card_eq.mp (Nat.add_right_cancel h)

variable [Finite V] [Nonempty V]
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C] (S : LMS C) {A : Row C}

theorem route_pad (x : S (A.reps (J → V))) :
    S.gate (.ofEquiv (permute (route d d' p))) (pad S (weave d) x) =
    pad S (weave d') x :=
  pad_reindex S _ _ _ _ (route_weave d d' p) _

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry

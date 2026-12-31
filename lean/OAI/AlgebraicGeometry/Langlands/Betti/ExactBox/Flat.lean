module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Mayer–Vietoris squares of vector spaces remain exact after tensor. -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti

open Function
open scoped TensorProduct

variable {K : Type} [Field K]

variable {X A B C : Type*} [AddCommGroup X] [Module K X]
  [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C]

structure ExactBox (l : X →ₗ[K] A) (r : X →ₗ[K] B) (a : A →ₗ[K] C) (b : B →ₗ[K] C) :
    Prop where
  sep {x y} : l x = l y → r x = r y → x = y
  glue (x y) : a x = b y ↔ ∃ z, l z = x ∧ r z = y
  split (z) : ∃ x y, a x - b y = z

namespace ExactBox
variable {l : X →ₗ[K] A} {r : X →ₗ[K] B} {a : A →ₗ[K] C} {b : B →ₗ[K] C}

variable (T : Type*) [AddCommGroup T] [Module K T]

lemma tensor (h : ExactBox l r a b) :
    ExactBox (l.rTensor T) (r.rTensor T) (a.rTensor T) (b.rTensor T) := by
  let e := TensorProduct.prodLeft K K A B T
  let p := l.prod r
  let q := a.comp (LinearMap.fst K A B) - b.comp (LinearMap.snd K A B)
  have L (z) : e (p.rTensor T z) = (l.rTensor T z, r.rTensor T z) := by
    induction z with
    | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]; rfl
    | tmul => exact TensorProduct.prodLeft_tmul ..
  have R (z) : q.rTensor T z = a.rTensor T (e z).1 - b.rTensor T (e z).2 := by
    induction z with
    | add _ _ h k =>
      rw [map_add,h,k,map_add,Prod.fst_add,Prod.snd_add,map_add,map_add,sub_add_sub_comm]
    | tmul x t =>
      rcases x with ⟨x,y⟩
      rw [show e _ = _ from TensorProduct.prodLeft_tmul _ _ _ _ _ x y t]
      exact TensorProduct.sub_tmul ..
  have m : Exact p q := by
    rintro ⟨x,y⟩
    change a x - b y = 0 ↔ ∃ z, (l z, r z) = (x,y)
    simp only [sub_eq_zero,h.glue,Prod.mk.injEq]
  constructor
  · intro x y u v
    have i : Injective p := fun _ _ w => h.sep (congrArg Prod.fst w) (congrArg Prod.snd w)
    exact Module.Flat.rTensor_preserves_injective_linearMap p i
      (e.injective (by rw [L,L,u,v]))
  · intro x y
    obtain ⟨z,w⟩ := e.surjective (x,y)
    have g := Module.Flat.rTensor_exact T m z
    rw [R,w,sub_eq_zero] at g
    rw [g]
    refine exists_congr fun _ => ?_
    rw [← e.injective.eq_iff,L,w,Prod.mk.injEq]
  · intro z
    have s : Surjective q := by
      intro t
      obtain ⟨x,y,k⟩ := h.split t
      exact ⟨(x,y),k⟩
    obtain ⟨w,k⟩ := LinearMap.rTensor_surjective T s z
    rw [R] at k
    exact ⟨_,_,k⟩

end ExactBox
end OAI.AlgebraicGeometry.Langlands.Betti

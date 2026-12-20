module
public import OAI.NumberTheory.BSD.AG.Space.AffineMap
public import OAI.NumberTheory.BSD.AG.Nary.Product

/-!
# Affine relative products and functions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.AG

variable {X Y : Space}

namespace IsProd

variable {A : Type} [CommRing A] {P : Space} [Over A P] [Over A X] [Over A Y]
variable {f : Hom P X} {g : Hom P Y}

open scoped TensorProduct
open Algebra.TensorProduct

/-- Tensor to global sections. -/
def OTensor (e : IsProd A f g) : O X ⊗[A] O Y →ₐ[A] O P :=
  Algebra.TensorProduct.lift (⟨f.reg,e.left⟩ : O X →ₐ[A] O P)
    (⟨g.reg,e.right⟩ : O Y →ₐ[A] O P)
    (fun _ _ => Commute.all ..)

@[simp] theorem OTensor_tmul (e : IsProd A f g) (a : O X) (b : O Y) :
    e.OTensor (a ⊗ₜ[A] b) = f.reg a * g.reg b :=
  by rw [OTensor,lift_tmul]; rfl

variable [Affine X] [Affine Y]

theorem bijective_OTensor (e : IsProd A f g) : Function.Bijective e.OTensor := by
  obtain ⟨h,hb,hx,hy⟩ := e.cart.ringPush_base.exists_bijective
  have he : h = e.OTensor.toRingHom := by
    apply ringHom_ext
    · rw [hx]
      apply RingHom.ext
      intro x
      change _ = e.OTensor (x ⊗ₜ[A] 1)
      rw [OTensor_tmul,map_one,mul_one]
    · rw [hy]
      apply RingHom.ext
      intro y
      change _ = e.OTensor (1 ⊗ₜ[A] y)
      rw [OTensor_tmul,map_one,one_mul]
  rw [he] at hb
  exact hb

end IsProd
end OAI.NumberTheory.BSD.AG

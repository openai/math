module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.KitSource

/-!
## Coordinates on period tensors, base coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

open scoped Matrix
open Module

variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {X A B : Type} [AddCommGroup X] [Module k X]

section
variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] (b : Basis ι k X)

def coord : PT k k X A ≃ₗ[k] (ι → A) :=
  PT.equivTensor .. ≪≫ₗ TensorProduct.comm _ _ _ ≪≫ₗ
    TensorProduct.congr (LinearEquiv.refl ..) b.equivFun ≪≫ₗ TensorProduct.piScalarRight ..

lemma co_tmul (x) (a : A) : coord b (PT.tmul k k x a) = (fun i => b.equivFun x i • a) := by
  simp [coord]

lemma co_right (f : A →ₗ[k] B) (x : PT k k X A) (i) :
    coord b (PT.map LinearMap.id f x) i = f (coord b x i) := by
  induction x using PT.induction_on with
  | zero => simp
  | add x y ih ih' => rw [map_add, map_add, Pi.add_apply, ih, ih', map_add, Pi.add_apply, map_add]
  | tmul => rw [PT.map_tmul, LinearMap.id_apply, co_tmul, co_tmul, map_smul]
end

section
variable [CommRing A] [Algebra k A] (b : Basis ι k X)

lemma co_rmul (a) (x : PT k k X A) (i) :
    coord b (PT.rmul k k X a x) i = a * coord b x i :=
  co_right _ (LinearMap.mul k A a) x i

lemma co_tmul' (x) (a : A) :
    coord b (PT.tmul k k x a) = a • (algebraMap k A ∘ b.equivFun x) := by
  funext i
  rw [co_tmul]
  dsimp only
  rw [Algebra.smul_def, mul_comm]
  rfl

lemma co_map [AddCommGroup B] [Module k B]
    (f : X →ₗ[k] X) (g : B →ₗ[k] A) (x : PT k k X B) :
    coord b (PT.map f g x) =
      (LinearMap.toMatrix b b f).map (algebraMap k A) *ᵥ (g ∘ coord b x) := by
  induction x using PT.induction_on with
  | zero =>
    have e : g ∘ (0 : ι → B) = 0 := funext fun _ => map_zero g
    rw [map_zero, map_zero, map_zero, e, Matrix.mulVec_zero]
  | add x y ih ih' =>
    rw [map_add, map_add, ih, ih', ← Matrix.mulVec_add, map_add]
    exact congrArg _ (funext fun _ => (map_add g _ _).symm)
  | tmul x a =>
    have e : g ∘ coord b (PT.tmul k k x a) = coord b (PT.tmul k k x (g a)) := by
      rw [co_tmul, co_tmul]
      exact funext fun _ => map_smul ..
    rw [PT.map_tmul, e, co_tmul', co_tmul', Matrix.mulVec_smul]
    congr 1
    funext i
    rw [← RingHom.map_mulVec, Basis.equivFun_apply, Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]
    rfl
end

variable {p : ℕ} [Fact p.Prime] {Y : FRep ℚ_[p] (Gp p)} {b : Basis ι ℚ_[p] Y}
  {ρ : Gp p →* Matrix ι ι ℤ_[p]}

lemma Realizes.act (h : Realizes ρ Y b) (g) (x) :
    b.equivFun (Y.ρ g x) = (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) *ᵥ b.equivFun x := by
  rw [← h g, Basis.equivFun_apply, Basis.equivFun_apply, LinearMap.toMatrix_mulVec_repr]

lemma Realizes.diag [CommRing A] [Algebra ℚ_[p] A] (h : Realizes ρ Y b)
    (σ : Representation ℚ_[p] (Gp p) A) (g x) :
    coord b (Y.diag σ g x) =
      (ρ g).map ((algebraMap ℚ_[p] A).comp (algebraMap ℤ_[p] ℚ_[p])) *ᵥ
        (σ g ∘ coord b x) := by
  change coord b (PT.map (Y.ρ g) (σ g) x)=_
  rw [co_map, h g]
  rfl

end OAI.NumberTheory.Langlands.BlochKato.TP.BKF

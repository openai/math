module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RealizationWeilTate

/-! The `VpC`-extension of `weilV`, by the same proofs. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.Common.AV
open GS
open scoped TensorProduct
variable {K : Type} [Field K]
variable (A : AV K) (p : Nat.Primes) [Algebra ℚ_[p] ℂ]

def weilVC :
    A.dual.VpC p →ₗ[ℂ] A.VpC p →ₗ[ℂ] (Gm K).VpC p :=
  ((LinearMap.baseChangeHom ℚ_[p] ℂ _ _).comp (A.weilV p)).liftBaseChange ℂ

lemma weilVC_tmul (a : ℂ) (y : A.dual.Vp p) :
    A.weilVC p (a ⊗ₜ[ℚ_[p]] y) = a • (A.weilV p y).baseChange ℂ := by
  rw [weilVC, LinearMap.liftBaseChange_tmul]
  rfl

lemma weilVC_tmul_tmul (a b : ℂ) (y : A.dual.Vp p) (x : A.Vp p) :
    A.weilVC p (a ⊗ₜ[ℚ_[p]] y) (b ⊗ₜ[ℚ_[p]] x) = (a * b) ⊗ₜ[ℚ_[p]] (A.weilV p y x) := by
  rw [weilVC_tmul, LinearMap.smul_apply, LinearMap.baseChange_tmul, TensorProduct.smul_tmul',
      smul_eq_mul]

lemma bijective_weilVC [NeZero (p.val : K)] : Function.Bijective (A.weilVC p) := by
  let h := IsBaseChange.comp_equiv (A.weilVEquiv p) _
    (isBaseChange_linearMap ℚ_[p] ℂ _ _)
  have : A.weilVC p = h.equiv.toLinearMap := by
    refine (TensorProduct.isBaseChange ℚ_[p] _ ℂ).algHom_ext _ _ fun x => ?_
    rw [TensorProduct.mk_apply, weilVC_tmul, LinearEquiv.coe_coe, h.equiv_tmul]
    rfl
  rw [this]
  exact h.equiv.bijective

def weilVCEquiv [NeZero (p.val : K)] :
    A.dual.VpC p ≃ₗ[ℂ] (A.VpC p →ₗ[ℂ] (Gm K).VpC p) :=
  LinearEquiv.ofBijective _ (A.bijective_weilVC p)

lemma weilVC_gal (g : GalAbs K) (y : A.dual.VpC p) (x : A.VpC p) :
    A.weilVC p (A.dual.ρVC p g y) (A.ρVC p g x) = (Gm K).ρVC p g (A.weilVC p y x) := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul => rw [ρVC_tmul, ρVC_tmul, weilVC_tmul_tmul, weilVC_tmul_tmul, ρVC_tmul, weilV_gal]

lemma weilVC_bidual (y : A.dual.VpC p) (x : A.VpC p) :
    A.dual.weilVC p (A.bidual.hom.onVpC p x) y = -A.weilVC p y x := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h', neg_add]
    | tmul =>
      rw [onVpC_tmul, weilVC_tmul_tmul, weilVC_tmul_tmul, weilV_bidual,
          TensorProduct.tmul_neg, mul_comm]

variable {A}

lemma weilVC_adj {B : AV K} (u : A.Hom B)
    (y : B.dual.VpC p) (x : A.VpC p) :
    B.weilVC p y (u.onVpC p x) = A.weilVC p ((dualHom u).onVpC p y) x := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul => rw [onVpC_tmul, onVpC_tmul, weilVC_tmul_tmul, weilVC_tmul_tmul, weilV_adj]

lemma IsPolarization.weilVC_skew {u : A.Hom A.dual} (h : IsPolarization u)
    (x y : A.VpC p) :
    A.weilVC p (u.onVpC p y) x = -A.weilVC p (u.onVpC p x) y := by
  induction y using _root_.TensorProduct.inductionOn with
  | add _ _ e e' => simp only [map_add, LinearMap.add_apply, e, e', neg_add]
  | tmul =>
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ e e' => simp only [map_add, LinearMap.add_apply, e, e', neg_add]
    | tmul =>
      rw [onVpC_tmul, onVpC_tmul, weilVC_tmul_tmul, weilVC_tmul_tmul, h.weilV_skew,
          TensorProduct.tmul_neg, mul_comm]

end BSD.Common.AV

end OAI.NumberTheory.BirchSwinnertonDyer

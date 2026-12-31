module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.Order.Filter.Basic

/-!
# Some tensor utilities for specialization modules
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

open Filter TensorProduct

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]
variable {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

variable (R S) in
/-- Include a base module. -/
def drip : M →ₛₗ[algebraMap R S] S ⊗[R] M where
  __ := (TensorProduct.mk R S M 1).toAddHom
  map_smul' r x := by
    change 1 ⊗ₜ[R] (r • x) = algebraMap R S r • 1 ⊗ₜ[R] x
    rw [smul_tmul', ← smul_tmul, Algebra.smul_def, smul_eq_mul]

/-- Substitute the coefficient ring S→T. -/
def spout (σ : S →ₐ[R] T) : S ⊗[R] M →ₛₗ[σ.toRingHom] T ⊗[R] M where
  __ := (σ.toLinearMap.rTensor M).toAddHom
  map_smul' a x := by
    change σ.toLinearMap.rTensor M (a • x) = σ a • σ.toLinearMap.rTensor M x
    induction x with
    | add x y i j => rw [smul_add, map_add, i, j, map_add, smul_add]
    | tmul b m =>
      rw [smul_tmul', smul_eq_mul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        smul_tmul', AlgHom.toLinearMap_apply, map_mul]
      rfl

lemma spout_tmul (σ : S →ₐ[R] T) (a : S) (x : M) :
    spout σ (a ⊗ₜ[R] x) = σ a ⊗ₜ[R] x := LinearMap.rTensor_tmul ..

/-- Substitute back to base. -/
def soak (τ : S →ₐ[R] R) : S ⊗[R] M →ₛₗ[τ.toRingHom] M :=
  (TensorProduct.lid R M).toLinearMap.comp (spout τ)

lemma soak_tmul (τ : S →ₐ[R] R) (a : S) (x : M) :
    soak τ (a ⊗ₜ[R] x) = τ a • x := by
  rw [soak, LinearMap.comp_apply, spout_tmul, LinearEquiv.coe_coe, lid_tmul]

lemma soak_drip (τ : S →ₐ[R] R) (x : M) : soak τ (drip R S x) = x :=
  (soak_tmul τ 1 x).trans (by rw [map_one, one_smul])

lemma spout_drip (σ : S →ₐ[R] T) (x : M) : spout σ (drip R S x) = drip R T x :=
  (spout_tmul σ 1 x).trans (by rw [map_one]; rfl)

lemma soak_natural (τ : S →ₐ[R] R) (f : M →ₗ[R] N) (x : S ⊗[R] M) :
    soak τ (f.baseChange S x) = f (soak τ x) := by
  induction x with
  | add _ _ i j => simp only [map_add, i, j]
  | tmul => rw [LinearMap.baseChange_tmul, soak_tmul, soak_tmul, map_smul]

lemma spout_natural (σ : S →ₐ[R] T) (f : M →ₗ[R] N) (x : S ⊗[R] M) :
    spout σ (f.baseChange S x) = f.baseChange T (spout σ x) := by
  induction x with
  | add _ _ i j => simp only [map_add, i, j]
  | tmul => rw [LinearMap.baseChange_tmul, spout_tmul, spout_tmul, LinearMap.baseChange_tmul]

lemma soak_spout (ρ : S →ₐ[R] R) (σ : S →ₐ[R] T) (τ : T →ₐ[R] R)
    (h : ∀ a, τ (σ a) = ρ a) (x : S ⊗[R] M) :
    soak τ (spout σ x) = soak ρ x := by
  induction x with
  | add _ _ i j => simp only [map_add, i, j]
  | tmul => rw [spout_tmul, soak_tmul, soak_tmul, h]

lemma soak_zero {I : Type} (F : Filter I) (σ : S →ₐ[R] T) (τ : I → S →ₐ[R] R)
    (hsurj : Function.Surjective σ)
    (h : ∀ a, σ a = 0 → ∀ m : M, ∀ᶠ i in F, τ i a • m = 0)
    (x : S ⊗[R] M) (hx : spout σ x = 0) :
    ∀ᶠ i in F, soak (τ i) x = 0 := by
  have ex := rTensor_exact M σ.toLinearMap.exact_subtype_ker_map hsurj
  obtain ⟨y,rfl⟩ := (ex x).mp hx
  clear hx
  induction y with
  | add _ _ i j =>
    exact (i.and j).mono fun z hz => by rw [map_add, map_add, hz.1, hz.2, add_zero]
  | tmul a m =>
    rw [LinearMap.rTensor_tmul]
    exact (h a.val a.property m).mono fun z hz => by rw [soak_tmul]; exact hz

lemma span_drip :
    Submodule.span S (Set.range (drip R S : M →ₛₗ[_] _)) = ⊤ := by
  refine top_unique fun x hx => ?_
  clear hx
  induction x with
  | add _ _ i j => exact Submodule.add_mem _ i j
  | tmul a m =>
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m,rfl⟩)

lemma spout_surj (σ : S →ₐ[R] T) (h : Function.Surjective σ) :
    Function.Surjective (spout σ : S ⊗[R] M →ₛₗ[_] _) := by
  intro x
  induction x with
  | add _ _ i j =>
    obtain ⟨_,rfl⟩ := i
    obtain ⟨_,rfl⟩ := j
    exact ⟨_,map_add ..⟩
  | tmul a m =>
    obtain ⟨_,rfl⟩ := h a
    exact ⟨_, spout_tmul ..⟩

lemma tensor_ann (a : R) (h : ∀ x : M, a • x = 0)
    (x : S ⊗[R] M) : algebraMap R S a • x = 0 := by
  induction x with
  | add _ _ i j => rw [smul_add, i, j, add_zero]
  | tmul => rw [smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul, h, tmul_zero]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Hues

module
public import OAI.NumberTheory.BSD.RADCOM.C02.Window.Cell
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Linear algebra for slots

Basic API for expansion of rational matrices to vector entries.
In particular `eval_expand` lets us check identities on scalars.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.SlotsLA

variable {ι κ ρ : Type*}
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

lemma dual_ext {v w : V} (h : ∀ φ : V →ₗ[ℚ] ℚ, φ v = φ w) : v = w :=
  Module.eval_apply_injective ℚ <| LinearMap.ext h

section
variable [Fintype ι]

@[simp]
lemma expand_rat (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) :
    expand ℚ f = f := by
  classical
  apply LinearMap.ext
  intro x
  funext j
  rw [expand_apply]
  conv => rhs; rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (Pi.single i (x i) : ι → ℚ) = x i • Pi.single i 1 := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

lemma map_expand (φ : V →ₗ[ℚ] W) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (x : ι → V) (j : κ) :
    φ (expand V f x j) = expand W f (fun i => φ (x i)) j := by
  classical
  simp only [expand_apply, map_sum, map_smul]

lemma eval_expand (φ : V →ₗ[ℚ] ℚ) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (x : ι → V) (j : κ) :
    φ (expand V f x j) = f (fun i => φ (x i)) j := by
  rw [map_expand, expand_rat]

lemma expand_smul (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (c : ι → ℚ) (v : V) :
    expand V f (fun i => c i • v) = fun j => f c j • v := by
  let φ : ℚ →ₗ[ℚ] V := LinearMap.toSpanSingleton ℚ V v
  funext j
  have h := map_expand φ f c j
  rw [expand_rat] at h
  exact h.symm

lemma expand_single [DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) (i : ι) (v : V) (j : κ) :
    expand V f (Pi.single i v) j = f (Pi.single i 1) j • v := by
  rw [expand_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro a _ h
    rw [Pi.single_eq_of_ne h, smul_zero]
  · simp

lemma expand_comp [Fintype κ] (g : (κ → ℚ) →ₗ[ℚ] ρ → ℚ) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ) :
    expand V (g.comp f) = (expand V g).comp (expand V f) := by
  apply LinearMap.ext
  intro x
  funext j
  refine dual_ext fun φ => ?_
  simp only [LinearMap.comp_apply, eval_expand]

lemma expand_relabel (e : ι ≃ κ) :
    expand V (relabel ℚ e).toLinearMap = (relabel V e).toLinearMap := by
  apply LinearMap.ext
  intro x
  funext j
  refine dual_ext fun φ => ?_
  rw [eval_expand]
  rfl

@[simp]
lemma expand_id : expand V (LinearMap.id : (ι → ℚ) →ₗ[ℚ] ι → ℚ) = LinearMap.id :=
  expand_relabel (.refl ι)

@[simp]
lemma expand_symm_apply [Fintype κ] (g : (ι → ℚ) ≃ₗ[ℚ] κ → ℚ) (x : ι → V) :
    expand V g.symm.toLinearMap (expand V g.toLinearMap x) = x := by
  funext i
  refine dual_ext fun φ => ?_
  simp only [eval_expand, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

@[simp]
lemma expand_apply_symm [Fintype κ] (g : (ι → ℚ) ≃ₗ[ℚ] κ → ℚ) (y : κ → V) :
    expand V g.toLinearMap (expand V g.symm.toLinearMap y) = y :=
  expand_symm_apply g.symm y

lemma expand_bijective [Fintype κ] (g : (ι → ℚ) ≃ₗ[ℚ] κ → ℚ) :
    Function.Bijective (expand V g.toLinearMap) :=
  Function.bijective_iff_has_inverse.mpr ⟨_, expand_symm_apply g, expand_apply_symm g⟩

end
end OAI.NumberTheory.BSD.RADCOM.C02.SlotsLA

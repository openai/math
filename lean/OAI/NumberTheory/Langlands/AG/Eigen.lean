module

public import OAI.NumberTheory.Langlands.AG.Parts

import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Grading by eigenspaces
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- Eigenspace. -/
def eigen (f : M →ₗ[ℚ] M) (a : ℚ) : Submodule ℚ M where
  carrier := {x | f x = a • x}
  zero_mem' := by simp
  add_mem' := by simp only [Set.mem_ofPred_eq]; intro _ _ hx hy; rw [map_add,hx,hy,smul_add]
  smul_mem' := by simp only [Set.mem_ofPred_eq]; intro r x h; rw [map_smul,h,smul_comm]

lemma mem_eigen {f : M →ₗ[ℚ] M} {a : ℚ} {x : M} :
    x ∈ eigen f a ↔ f x = a • x := Iff.rfl

lemma split_eigen {f : M →ₗ[ℚ] M} {w : ℤ → ℚ}
    (hw : Function.Injective w)
    (h : Submodule.span ℚ {x | ∃ i, x ∈ eigen f (w i)} = ⊤) :
    SplitGrading (fun i => eigen f (w i)) where
  span := h
  exists_proj i := by
    let S := fun j => eigen f (w j)
    have ind : iSupIndep S := by
      have : eigen f = Module.End.eigenspace f := by ext; exact Module.End.mem_eigenspace_iff.symm
      unfold S; rw [this]; exact (Module.End.eigenspaces_iSupIndep f).comp hw
    let s := ⨆ j, ⨆ _ : j ≠ i, S j
    have le {j} (hj : j ≠ i) : S j ≤ s := le_iSup₂ (f := fun j _ => S j) j hj
    have c : IsCompl (S i) s := by
      refine ⟨ind i,codisjoint_iff_le_sup.mpr ?_⟩
      rw [← h, Submodule.span_le]
      rintro x ⟨j,hx⟩
      rcases eq_or_ne j i with rfl | hj
      · exact Submodule.mem_sup_left hx
      · exact Submodule.mem_sup_right (le hj hx)
    refine ⟨(S i).projection s c, fun j x hx => ?_⟩
    rcases eq_or_ne i j with rfl | h
    · rw [ite_eq_left rfl]
      exact Submodule.projection_apply_left c ⟨_,hx⟩
    · rw [ite_eq_right h]
      exact Submodule.projection_apply_right c ⟨_,le (Ne.symm h) hx⟩

lemma eigen_inter_zero {f : M →ₗ[ℚ] M} {a b : ℚ}
    (hab : a ≠ b) {x : M} (ha : x ∈ eigen f a) (hb : x ∈ eigen f b) : x = 0 := by
  have : (a-b) • x = 0 := by
    rw [sub_smul, ← mem_eigen.mp ha, ← mem_eigen.mp hb, sub_self]
  exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab)

/-- A diagonalizable operator without zero eigenvalue is invertible. -/
lemma eigen_bijective {f : M →ₗ[ℚ] M} {w : ℤ → ℚ}
    (s : SplitGrading (fun i => eigen f (w i))) (hw : ∀ i, w i ≠ 0) :
    Function.Bijective f := by
  let g := gradeLift (fun i => eigen f (w i)) (fun i => (w i)⁻¹ • LinearMap.id)
  have eg {i : ℤ} {x} (hx : x ∈ eigen f (w i)) : g x = (w i)⁻¹ • x :=
    s.lift _ hx
  constructor
  · apply Function.LeftInverse.injective (g := g)
    intro x
    induction x using s.inductionOn with
    | homog i x hx => rw [mem_eigen.mp hx, map_smul, eg hx, smul_inv_smul₀ (hw i)]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  · intro x
    refine ⟨g x,?_⟩
    induction x using s.inductionOn with
    | homog i x hx => rw [eg hx, map_smul, mem_eigen.mp hx, inv_smul_smul₀ (hw i)]
    | add x y hx hy => rw [map_add,map_add,hx,hy]

end OAI.NumberTheory.Langlands.AG

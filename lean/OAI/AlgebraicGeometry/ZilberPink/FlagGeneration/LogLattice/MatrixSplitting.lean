module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice.Splitting

/-!
# Matrix variant of splitting lemma
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.LogLattice
open Polynomial Matrix OAI.NumberTheory.Transcendence

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n]

theorem splitting_mat (M : Submodule k[X] (Matrix n n k[X])) (ω : n → ℤ)
    (u : k[X]) (hu : u.eval 0 ≠ 0)
    (hm : ∀ A, u ^ 2 • A ∈ M)
    (mul : ∀ A ∈ M, ∀ T, A * T ∈ M) :
    ∃ (δ : n → ℤ) (B D : Matrix n n k[X]),
      Split u u.natDegree ω δ B D ∧ B ∈ M ∧
        (∀ A ∈ M, ∃ T, B * T = A) := by
  let repeatCol : (n → k[X]) →ₗ[k[X]] Matrix n n k[X] := {
    toFun := fun v => Matrix.of fun i _ => v i
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  obtain ⟨δ,B,D,s,hb,span⟩ := splitting (M.comap repeatCol) ω u hu
    (fun v => hm (repeatCol v))
  refine ⟨δ,B,D,s,?_,?_⟩
  · have eq : B = ∑ j, repeatCol (B.col j) * Matrix.single j j 1 := by
      ext i k : 1
      simp [Matrix.sum_apply,mul_apply,Matrix.single,ite_and,mul_ite,repeatCol]
      rfl
    rw [eq]
    exact M.sum_mem fun j _ => mul _ (hb j) _
  · intro A hA
    have hc (j : n) : repeatCol (A.col j) ∈ M := by
      let T : Matrix n n k[X] := .of (fun i _ => if i = j then 1 else 0)
      have eq : repeatCol (A.col j) = A * T := by
        ext i l : 1
        simp [T,mul_apply,mul_ite,repeatCol]
        rfl
      rw [eq]
      exact mul _ hA T
    choose v hv using fun j => span (A.col j) (hc j)
    exact ⟨Matrix.of fun i j => v j i, Matrix.ext fun i j => congrFun (hv j) i⟩

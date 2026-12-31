module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO.Terms

/-!
# Expansion remainders

We write the mistake at order `N` (the first omitted index) as a remainder symbol.
These definitions are convenient for differentiation and other identities.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix.Norms.Elementwise

variable {d : ℕ}

def compRem (τ : ℝ) (N : ℕ) (a b : Symb d) : Symb d :=
  comp τ a b - ∑ j ∈ Finset.range N, compTerm τ j a b

def rebaseRem (s : ℝ) (N : ℕ) (a : Symb d) : Symb d :=
  rebase s a - ∑ j ∈ Finset.range N, rebaseTerm s j a

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

def compRemM (τ : ℝ) (N : ℕ) (a : Symb d (Matrix ι κ ℂ)) (b : Symb d (Matrix κ ν ℂ)) :
    Symb d (Matrix ι ν ℂ) :=
  compM τ a b - ∑ j ∈ Finset.range N, compTerm τ j a b

def rebaseRemM (s : ℝ) (N : ℕ) (a : Symb d (Matrix ι κ ℂ)) : Symb d (Matrix ι κ ℂ) :=
  rebaseM s a - ∑ j ∈ Finset.range N, rebaseTerm s j a

@[simp] lemma compRem_zero (τ : ℝ) (a b : Symb d) :
    compRem τ 0 a b = comp τ a b := by simp [compRem]

@[simp] lemma rebaseRem_zero (τ : ℝ) (a : Symb d) :
    rebaseRem τ 0 a = rebase τ a := by simp [rebaseRem]

@[simp] lemma compRemM_zero (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) (b : Symb d (Matrix κ ν ℂ)) :
    compRemM τ 0 a b = compM τ a b := by simp [compRemM]

@[simp] lemma rebaseRemM_zero (τ : ℝ) (a : Symb d (Matrix ι κ ℂ)) :
    rebaseRemM τ 0 a = rebaseM τ a := by simp [rebaseRemM]

lemma compRem_succ (τ : ℝ) (N : ℕ) (a b : Symb d) :
    compRem τ (N + 1) a b = compRem τ N a b - compTerm τ N a b := by
  rw [compRem, compRem, Finset.sum_range_succ, sub_add_eq_sub_sub]

lemma rebaseRem_succ (τ : ℝ) (N : ℕ) (a : Symb d) :
    rebaseRem τ (N + 1) a = rebaseRem τ N a - rebaseTerm τ N a := by
  rw [rebaseRem, rebaseRem, Finset.sum_range_succ, sub_add_eq_sub_sub]

lemma compRemM_succ (τ : ℝ) (N : ℕ) (a : Symb d (Matrix ι κ ℂ)) (b : Symb d (Matrix κ ν ℂ)) :
    compRemM τ (N + 1) a b = compRemM τ N a b - compTerm τ N a b := by
  rw [compRemM, compRemM, Finset.sum_range_succ, sub_add_eq_sub_sub]

lemma rebaseRemM_succ (τ : ℝ) (N : ℕ) (a : Symb d (Matrix ι κ ℂ)) :
    rebaseRemM τ (N + 1) a = rebaseRemM τ N a - rebaseTerm τ N a := by
  rw [rebaseRemM, rebaseRemM, Finset.sum_range_succ, sub_add_eq_sub_sub]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PDO

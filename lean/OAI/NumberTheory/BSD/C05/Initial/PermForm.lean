module

public import OAI.NumberTheory.BSD.C04.Herm.Defs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.Sep

open scoped Classical Matrix

variable {P : Type*} [Fintype P] (π : Equiv.Perm P)

/-- Normalized bilinear pairing with a permutation. -/
def permBilin : (P → ℝ) →ₗ[ℝ] (P → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y => (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card P)
      map_add' := by simp [mul_add, Finset.sum_add_distrib, add_div]
      map_smul' := by
        intro c y
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← mul_div_assoc, Finset.mul_sum]
        simp only [mul_left_comm] }
  map_add' x y := by ext; simp [add_mul, Finset.sum_add_distrib, add_div]
  map_smul' c x := by ext; simp [mul_assoc, ← Finset.mul_sum, mul_div_assoc]

theorem permBilin_apply (x y) :
    permBilin π x y = (∑ i, x i * y (π i)) / Real.sqrt (Fintype.card P) := rfl

theorem permBilin_symm (x y) : permBilin π.symm y x = permBilin π x y := by
  rw [permBilin_apply, permBilin_apply, ← Equiv.sum_comp π]
  simp [mul_comm]

/-- The same charge as a symmetric matrix with vanishing diagonal blocks. -/
def permForm : Herm (P ⊕ P) ℝ :=
  Herm.fromBlocks 0
    (.of fun i j => if π i = j then 1 / (2 * Real.sqrt (Fintype.card P)) else 0)
    0

@[simp]
theorem permForm_ll (i j) : permForm π (.inl i) (.inl j) = 0 := rfl

@[simp]
theorem permForm_rr (i j) : permForm π (.inr i) (.inr j) = 0 := rfl

theorem permForm_lr [DecidableEq P] (i j) : permForm π (.inl i) (.inr j) =
    if π i = j then 1 / (2 * Real.sqrt (Fintype.card P)) else 0 := by
  simp [permForm]

theorem permForm_rl [DecidableEq P] (i j) : permForm π (.inr i) (.inl j) =
    if π.symm i = j then 1 / (2 * Real.sqrt (Fintype.card P)) else 0 := by
  rw [(permForm π).symm, permForm_lr]
  exact if_congr (eq_comm.trans (Equiv.symm_apply_eq _).symm) rfl rfl

theorem trace_permForm : (permForm π).trace = 0 := by
  simp [Herm.trace_eq, Matrix.trace]

theorem permForm_left (x : P ⊕ P → ℝ) (i) :
    ((permForm π).mat *ᵥ x) (.inl i) = x (.inr (π i)) / (2 * Real.sqrt (Fintype.card P)) := by
  simp [Matrix.mulVec, dotProduct, permForm_lr]
  ring

theorem permForm_right (x : P ⊕ P → ℝ) (j) :
    ((permForm π).mat *ᵥ x) (.inr j) = x (.inl (π.symm j)) / (2 * Real.sqrt (Fintype.card P)) := by
  simp [Matrix.mulVec, dotProduct, permForm_rl]
  ring

theorem dot_permForm (x y : P ⊕ P → ℝ) :
    x ⬝ᵥ ((permForm π).mat *ᵥ y) =
      (permBilin π (x ∘ Sum.inl) (y ∘ Sum.inr) +
       permBilin π (y ∘ Sum.inl) (x ∘ Sum.inr)) / 2 := by
  rw [← permBilin_symm π (y ∘ Sum.inl)]
  simp [dotProduct, permBilin_apply, permForm_left, permForm_right,
    div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  ring

theorem quad_permForm (x : P ⊕ P → ℝ) :
    (permForm π).quad x = permBilin π (x ∘ Sum.inl) (x ∘ Sum.inr) := by
  rw [Herm.quad_eq, star_trivial, dot_permForm]
  ring

end OAI.NumberTheory.BSD.Sep

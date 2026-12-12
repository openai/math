module

public import OAI.NumberTheory.ABC.Transport.Core

/-!
# Discrepancy and cost identities

Elementary identities used in composing transports (Section 7.1).
-/

public section

namespace OAI.NumberTheory.ABC.Transport

open Matrix
open scoped Kronecker

variable {ι κ τ V B K : Type}

section Discrepancy

variable [CommRing K]

theorem discrepancy_apply (x y : ι → Matrix V B K) (R : Matrix ι ι K)
    (i : ι × V) (j : ι × B) :
    discrepancy x y R i j =
      R i.1 j.1 * (x j.1 i.2 j.2 - y i.1 i.2 j.2) := rfl

/-- Main composition rule (manuscript, §7.1). -/
theorem discrepancy_mul [Fintype ι] [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq B]
    (x y z : ι → Matrix V B K) (R S : Matrix ι ι K) :
    discrepancy x z (S * R) =
      (S ⊗ₖ (1 : Matrix V V K)) * discrepancy x y R +
      discrepancy y z S * (R ⊗ₖ (1 : Matrix B B K)) := by
  ext ⟨i, v⟩ ⟨j, b⟩
  simp only [discrepancy_apply, mul_apply, Matrix.add_apply, Fintype.sum_prod_type,
    Finset.sum_mul, kroneckerMap_apply, one_apply, mul_ite, ite_mul, zero_mul,
    mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem discrepancy_blockDiagonal [DecidableEq κ]
    (x y : ι × κ → Matrix V B K) (R : κ → Matrix ι ι K) :
    discrepancy x y (blockDiagonal R) =
      (blockDiagonal fun k =>
        discrepancy (fun i => x (i, k)) (fun i => y (i, k)) (R k)).submatrix
          (fun u => ((u.1.1, u.2), u.1.2)) (fun u => ((u.1.1, u.2), u.1.2)) := by
  ext ⟨⟨i, k⟩, v⟩ ⟨⟨j, l⟩, b⟩
  simp only [submatrix_apply, blockDiagonal_apply, discrepancy_apply]
  by_cases h : k = l
  · subst l
    simp only [ite_true]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

end Discrepancy

section Reduction

variable (p : ℕ)

theorem red_apply (R : Matrix ι κ ℤ) (i : ι) (k : κ) :
    red p R i k = R i k := rfl

theorem red_one [DecidableEq ι] : red p (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)

theorem red_mul [Fintype κ] (R : Matrix ι κ ℤ) (S : Matrix κ τ ℤ) :
    red p (R * S) = red p R * red p S :=
  Matrix.map_mul

theorem red_blockDiagonal [DecidableEq κ] (R : κ → Matrix ι τ ℤ) :
    red p (blockDiagonal R) = blockDiagonal (fun k => red p (R k)) :=
  blockDiagonal_map _ _ (_root_.map_zero _)

end Reduction

namespace RowCost

variable [Fintype κ] {R : Matrix ι κ ℤ} {h k : ℝ}

theorem mono (hR : RowCost R h) (hh : h ≤ k) : RowCost R k :=
  fun i => (hR i).trans (Real.exp_le_exp.mpr hh)

theorem entry_le (hR : RowCost R h) (i : ι) (j : κ) :
    |(R i j : ℝ)| ≤ Real.exp h :=
  (Finset.single_le_sum (fun x _ => abs_nonneg (R i x : ℝ)) (Finset.mem_univ j)).trans (hR i)

theorem one [DecidableEq κ] : RowCost (1 : Matrix κ κ ℤ) 0 := by
  intro i
  simp [one_apply, apply_ite]

theorem submatrix {σ : Type} [Fintype σ] (hR : RowCost R h)
    (f : τ → ι) (g : σ ≃ κ) : RowCost (R.submatrix f g) h := by
  intro t
  exact le_trans (g.sum_comp (fun j => |(R (f t) j : ℝ)|)).le (hR (f t))

theorem blockDiagonal [Fintype τ] [DecidableEq τ] {Q : τ → Matrix ι κ ℤ}
    (hQ : ∀ t, RowCost (Q t) h) : RowCost (blockDiagonal Q) h := by
  rintro ⟨i, t⟩
  simpa [Fintype.sum_prod_type, blockDiagonal_apply, apply_ite] using hQ t i

theorem mul [Fintype τ] {S : Matrix κ τ ℤ}
    (hR : RowCost R h) (hS : RowCost S k) : RowCost (R * S) (h + k) := by
  intro i
  calc
    _ ≤ ∑ t, ∑ j, |(R i j : ℝ)| * |(S j t : ℝ)| := by
      simp only [mul_apply, Int.cast_sum, Int.cast_mul, ← abs_mul]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(R i j : ℝ)| * Real.exp k := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hS j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hR i) (Real.exp_pos _).le

end RowCost

end OAI.NumberTheory.ABC.Transport

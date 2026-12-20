module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

public section
namespace OAI.NumberTheory.BSD.RADCOM.QMat
open scoped RealInnerProductSpace

variable {ι κ γ : Type}

theorem inner_sq_cov (M : QMat ι κ) (N : QMat κ γ) :
    ⟪M.sq, N.cov⟫ = ‖M * N‖ ^ 2 := by
  rw [← HMat.inner_mat, HMat.mat_sq, HMat.mat_cov,
    inner_mul_left, adj_adj, ← mul_assoc, ← inner_mul_right, real_inner_self_eq_norm_sq]


theorem sq_sum_le {α : Type*} (s : Finset α) (a : α → ℝ) (M : α → QMat ι κ) :
    (∑ i ∈ s, a i • M i).sq ≤ (∑ i ∈ s, a i ^ 2) • ∑ i ∈ s, (M i).sq := by
  rw [HMat.le_iff]
  intro x
  rw [sq_quad, sum_mul, ← HMat.inner_cov, real_inner_smul_left, sum_inner]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simpa [smul_mul, norm_smul, inner_sq_cov] using
    Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖a i‖) (fun i => ‖M i * x‖)

theorem orthonormal_unitRow : Orthonormal ℝ (unitRow (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_def, adj_unitRow, unitRow_mul_unitCol]
  split <;> simp


theorem sq_sum_rat_le {α : Type*} (s : Finset α) (a : α → ℚ) (M : α → QMat ι κ) :
    (∑ i ∈ s, a i • M i).sq ≤ (∑ i ∈ s, a i ^ 2) • ∑ i ∈ s, (M i).sq := by
  simp only [← Rat.cast_smul_eq_qsmul ℝ]
  simpa using sq_sum_le s (fun i => a i) M

theorem sq_sub_le (M N : QMat ι κ) :
    (M-N).sq ≤ (2:ℚ) • (M.sq + N.sq) := by
  have h := sq_sum_rat_le Finset.univ (fun i : Bool => if i then 1 else -1)
    (fun i => if i then M else N)
  simpa [sub_eq_add_neg, one_add_one_eq_two] using h

theorem norm_sq_sum_unitRow {α : Type*} (s : Finset α)
    (a : α → ℝ) (p : α → ι) (hp : Function.Injective p) :
    ‖∑ i ∈ s, a i • unitRow (p i)‖ ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simpa only [Function.comp_apply, conj_trivial, pow_two] using
    (orthonormal_unitRow.comp p hp).inner_sum a a s

end OAI.NumberTheory.BSD.RADCOM.QMat

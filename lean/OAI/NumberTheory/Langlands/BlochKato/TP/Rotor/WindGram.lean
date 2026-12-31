module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Trace recurrence along arbitrary strings

On a string of positive winds the Gram matrix (in orthogonalized
coordinates) is determined by trace on wound ratios. Thus any relation
on successive powers of one wind transfers to the string.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Rotor

open Matrix

variable {K J : Type} [Group K] [Fintype J] [DecidableEq J]

/-- A change of coordinates making the action orthogonal. -/
structure Refraction (U : K → Matrix J J ℝ) where
  bend : Matrix J J ℝ ≃ₐ[ℝ] Matrix J J ℝ
  det (A) : (bend A).det = A.det
  trace (A) : (bend A).trace = A.trace
  inv (g) : bend (U g⁻¹) = (bend (U g))ᵀ

omit [DecidableEq J] in
private theorem pass_gram {n : ℕ} (A B : Fin n → Matrix J J ℝ)
    (h : ∀ i j, i ≤ j → (B j * (B i)ᵀ).trace = (A j * (A i)ᵀ).trace)
    (c : Fin n → ℝ) (ha : ∑ i, c i • A i = 0) :
    ∑ i, c i • B i = 0 := by
  have hp i j : (B j * (B i)ᵀ).trace = (A j * (A i)ᵀ).trace := by
    rcases le_total i j with hij|hij
    · exact h _ _ hij
    · rw [← trace_transpose, transpose_mul, transpose_transpose, h _ _ hij,
        ← trace_transpose, transpose_mul, transpose_transpose]
  let C := ∑ i, c i • B i
  have hC : (C * Cᵀ).trace = 0 := by
    calc
      _ = ((∑ i, c i • A i) * (∑ i, c i • A i)ᵀ).trace := by
        simp only [C, transpose_sum, transpose_smul, Finset.sum_mul, Finset.mul_sum,
          smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, hp]
      _ = 0 := by rw [ha, zero_mul, trace_zero]
  simp only [trace, diag_apply, Matrix.mul_apply, transpose_apply] at hC
  have hi i := Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (C i j)) (s := Finset.univ)
  show C = 0
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (C i j))).mp hC
  exact mul_self_eq_zero.mp ((hi i).mp (h1 i (Finset.mem_univ _)) j (Finset.mem_univ _))

variable [TopologicalSpace K] {p : ℕ} [Fact p.Prime] {R : Rotor K p J}

namespace Sound

theorem X_pow (h : R.Sound) (a) (n : ℕ) : R.X (a ^ n) = R.X a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.X_one]
  | succ n ih => rw [pow_succ, pow_succ, h.X_mul, ih]

theorem P_pow (h : R.Sound) (σ) (n : ℕ) : R.P (σ ^ n) = R.P σ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, h.P_one]
  | succ n ih => rw [pow_succ, pow_succ, h.P_mul, ih]

theorem det_U (h : R.Sound) (L : Refraction R.U) (g : K) : (R.U g).det ^ 2 = 1 := by
  have hg : (R.U g⁻¹).det = (R.U g).det := by
    rw [← L.det, L.inv, det_transpose, L.det]
  rw [sq, ← hg]
  nth_rw 2 [hg]
  rw [← det_mul, ← h.U_mul, inv_mul_cancel, h.U_one, det_one]

private theorem dot (h : R.Sound) (L : Refraction R.U) (a b : TimeGroup K) :
    (L.bend (R.X b) * (L.bend (R.X a))ᵀ).trace =
    Real.exp (2 * R.rate * a.1.toAdd) * (R.X (b/a)).trace := by
  have he : (L.bend (R.X a))ᵀ = Real.exp (2 * R.rate * a.1.toAdd) • L.bend (R.X (a⁻¹)) := by
    rw [h.X_time, h.X_time (a⁻¹), map_smul, transpose_smul, map_smul, smul_smul, Prod.snd_inv,
      L.inv, ← Real.exp_add]
    congr 2
    rw [Prod.fst_inv, toAdd_inv]
    ring
  rw [he, mul_smul_comm, ← map_mul, ← h.X_mul, trace_smul, L.trace,
    smul_eq_mul, div_eq_mul_inv]

open TimeGroup

omit [TopologicalSpace K] in
theorem scale_pow (w : TimeGroup K) (i : ℕ) : scale (w ^ i) = scale w ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, scale_mul, ih]

theorem pass_wind (h : R.Sound) (L : Refraction R.U)
    {n : ℕ} (w : TimeGroup K) (z : Fin (n+1) → TimeGroup K)
    (ratios : ∀ i j : Fin (n+1), i < j →
      scale (z j / z i) = scale w ^ (j.val - i.val) ∧
      (R.X (z j / z i)).trace = (R.X (w ^ (j.val - i.val))).trace)
    (c : Fin (n+1) → ℝ) (relation : ∑ i, c i • R.X w ^ i.val = 0) :
    ∑ i, c i • R.X (z i) = 0 := by
  let y (i : Fin (n+1)) := w ^ i.val * z 0
  have s (i) : (z i).1.toAdd = (y i).1.toAdd := by
    rcases (Fin.zero_le i).eq_or_lt with he|hi
    · simp [← he, y]
    · apply Real.exp_injective
      show scale _ = scale _
      have hr := (ratios 0 i hi).1
      rw [scale_div, div_eq_iff (scale_ne_zero _)] at hr
      rw [hr]
      simp [y, scale_mul, scale_pow]
  apply L.bend.injective
  simp only [map_sum, map_smul, map_zero]
  apply pass_gram (fun i => L.bend (R.X (y i)))
  · intro i j hij
    rw [h.dot, h.dot, s i]
    rcases hij.eq_or_lt with he|hij
    · rw [he, div_self', div_self']
    · rw [(ratios i j hij).2]
      simp [y, pow_sub _ (Fin.le_def.mp hij.le)]
      rw [div_eq_mul_inv]
  · simp only [y, h.X_mul, h.X_pow, ← map_smul, ← map_sum, ← smul_mul_assoc, ← Finset.sum_mul]
    rw [relation, zero_mul, map_zero]

end Sound
end OAI.NumberTheory.Langlands.BlochKato.TP.Rotor

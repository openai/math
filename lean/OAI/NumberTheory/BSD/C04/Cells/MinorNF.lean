module

public import OAI.NumberTheory.RankCircuits.Place
public import Mathlib.LinearAlgebra.Matrix.Rank
import OAI.NumberTheory.BSD.C04.Cells.Minor
import OAI.NumberTheory.RankCircuits.Place.Product
import OAI.NumberTheory.RankCircuits.Cash

open Matrix OAI.NumberTheory.RankCircuits Module Real

namespace OAI.NumberTheory.BSD.C04.Minor

variable {K : Type*} [Field K] [NumberField K]

public lemma fin_log_lower (x : K) (v : FinPlace K) (C : ℝ)
    (hint : ∀ w : FinPlace K, ‖w.2 x‖ ≤ 1)
    (harch : ∀ σ : Arch K, log ‖σ x‖ ≤ C) :
    -(finrank ℚ K : ℝ) * C ≤ log ‖v.2 x‖ := by
  classical
  let g : Place K → ℝ
    | .arch _ => C
    | .fin w => if w = v then log ‖w.2 x‖ else 0
  have h : 0 ≤ psum g := by
    rw [← psum_log x]
    refine psum_mono (cofinite_log x) ?_ ?_
    · rw [cofinite_place]
      filter_upwards [Filter.eventually_cofinite_ne v] with w hw
      exact ite_eq_right hw
    · rintro (σ|w)
      · exact harch σ
      · simp only [g, Place.fin_abs]
        split
        · exact le_rfl
        · exact log_nonpos (norm_nonneg _) (hint w)
  rw [psum_finite_basic {v} (fun w h => ite_eq_right (by simpa using h))] at h
  simp [g, Arch, NumberField.Embeddings.card] at h
  cash only [h, Module.finrank_pos (R := ℚ) (M := K)]

omit [NumberField K] in
public lemma fin_det {k : ℕ} (v : FinPlace K) (A : Matrix (Fin k) (Fin k) K)
    (h : ∀ i j, ‖v.2 (A i j)‖ ≤ 1) :
    ‖v.2 A.det‖ ≤ 1 := by
  rw [v.2.map_det, det_apply']
  change (∑ _, _) ∈ cpInt _
  exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => h _ _)

public lemma det_arch {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (C F : ℝ)
    (hk : (k : ℝ) ≤ exp F) (ha : ∀ i j, ‖A i j‖ ≤ exp C) :
    ‖A.det‖ ≤ exp (k * (F + C)) := by
  rw [det_apply']
  apply (norm_sum_le_of_le (n := fun _ => exp C ^ k) _ ?_).trans
  · rw [exp_nat_mul, exp_add, mul_pow]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    gcongr
    exact (show (_ : ℝ) ≤ (k : ℝ) ^ k from by exact_mod_cast Nat.factorial_le_pow k).trans
      (pow_le_pow_left₀ (by positivity) hk _)
  · intro σ _
    have hs : ‖((σ.sign : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or σ.sign with h|h <;> simp [h]
    rw [norm_mul, hs, one_mul, norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => norm_nonneg _) (fun i _ => ha (σ i) i)

variable {m n : Type*} [Fintype m] [Fintype n]

omit [NumberField K] in
public theorem factor_fin (A : Matrix m n K) (v : FinPlace K)
    (hint : ∀ i j, ‖v.2 (A i j)‖ ≤ 1) :
    ∃ (B : Matrix m (Fin A.rank) K) (S : Matrix (Fin A.rank) n K),
      B * S = A ∧ (∀ i j, ‖v.2 (B i j)‖ ≤ 1) ∧ ∀ i j, ‖v.2 (S i j)‖ ≤ 1 := by
  obtain ⟨r, _, _, B, -, h, b⟩ := factor A (Place.fin v).abs
  exact ⟨B, A.submatrix r id, h, b, fun _ _ => hint _ _⟩

public theorem thin_fin (A : Matrix m n K) (v : FinPlace K) (C F : ℝ)
    (hk : (A.rank : ℝ) ≤ exp F)
    (hint : ∀ (w : FinPlace K) i j, ‖w.2 (A i j)‖ ≤ 1)
    (harch : ∀ (σ : Arch K) i j, ‖σ (A i j)‖ ≤ exp C)
    (t : K) :
    ∃ k, k ≤ A.rank ∧
      ((A.rank : ℝ)-k) * (-log ‖v.2 t‖) ≤ (finrank ℚ K : ℝ) * (A.rank * (F+C)) ∧
      ∃ (B : Matrix (Fin k) m K) (S : Matrix n (Fin k) K),
        B * A * S = t • 1 ∧ (∀ i j, ‖v.2 (B i j)‖ ≤ 1) ∧ ∀ i j, ‖v.2 (S i j)‖ ≤ 1 := by
  classical
  obtain ⟨r,c,h⟩ := exists_minor A
  obtain ⟨k,hk',hv,r',c',S,hS,hSi⟩ := thin (Place.fin v).abs t A r c h
    (fun _ _ => fin_det v _ fun _ _ => hint v _ _)
  refine ⟨k,hk',?_,(1 : Matrix m m K).submatrix r' id,
    (1 : Matrix n n K).submatrix id c' * S,?_,?_,?_⟩
  · have l := log_le_log ((Place.fin v).abs.pos h) hv
    rw [log_pow, Nat.cast_sub hk', Place.fin_abs, Place.fin_abs] at l
    have ha (σ : Arch K) :
        log ‖σ (A.submatrix r c).det‖ ≤ A.rank * (F+C) := by
      rw [log_le_iff_le_exp (norm_pos_iff.mpr ((map_ne_zero σ).mpr h)), σ.map_det]
      exact det_arch _ _ _ hk fun _ _ => harch σ _ _
    have hf := fin_log_lower (A.submatrix r c).det v _ (fun w => fin_det w _ fun _ _ => hint w _ _) ha
    rw [neg_mul] at hf
    rw [mul_neg]
    exact neg_le.mp (hf.trans l)
  · have hm := congrArg (fun T : Matrix m n K => T.submatrix r' c')
      (show (1 : Matrix m m K) * A * (1 : Matrix n n K) = A from by simp)
    rw [submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id] at hm
    rw [← Matrix.mul_assoc, hm, hS]
  · intro i j
    simp [one_apply]; split <;> simp
  · intro i j
    rw [mul_apply, map_sum]
    change (∑ _, _) ∈ cpInt _
    refine sum_mem fun _ _ => ?_
    rw [map_mul]
    refine mul_mem ?_ (hSi ..)
    simp [one_apply]; split <;> simp

end OAI.NumberTheory.BSD.C04.Minor

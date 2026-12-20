module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

@[expose] public section

open Matrix

namespace OAI.NumberTheory.BSD.C04.Minor

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]

omit [Fintype m] in
private lemma colbasis (A : Matrix m n K) {r : ℕ} (h : A.rank = r) :
    ∃ c : Fin r → n, LinearIndependent K (A.submatrix id c).col := by
  classical
  obtain ⟨b, -, -, hspan, hli⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty K A.col) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at hspan
  have hsp : Submodule.span K (A.col '' b) = Submodule.span K (Set.range A.col) :=
    le_antisymm (Submodule.span_mono (Set.image_subset_range ..)) (Submodule.span_le.mpr hspan)
  have hb : Fintype.card b = r := by
    rw [rank_eq_finrank_span_cols, ← hsp, Set.image_eq_range,
      finrank_span_eq_card hli] at h
    exact h
  let e := (Fintype.equivFinOfCardEq hb).symm
  exact ⟨Subtype.val ∘ e, LinearIndependent.comp hli e e.injective⟩

/-- There is a nonsingular square minor of size the rank. -/
theorem exists_minor (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨r, hr⟩ := colbasis Aᵀ (rank_transpose A)
  have hr' : (A.submatrix r id).rank = A.rank := by
    change LinearIndependent K (A.submatrix r id).row at hr
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hr, Fintype.card_fin]
  obtain ⟨c, hc⟩ := colbasis _ hr'
  exact ⟨r,c, ((isUnit_iff_isUnit_det _).mp
    (linearIndependent_cols_iff_isUnit.mp hc)).ne_zero⟩

/-- Recover all rows from those in a nonsingular minor of full rank. -/
theorem reconstruct (A : Matrix m n K)
    {r : Fin A.rank → m} {c : Fin A.rank → n}
    (h : (A.submatrix r c).det ≠ 0) :
    ∃ B : Matrix m (Fin A.rank) K, B.submatrix r id = 1 ∧ B * A.submatrix r id = A := by
  let R := A.submatrix r id
  let C := A.submatrix r c
  have unit : IsUnit C.det := isUnit_iff_ne_zero.mpr h
  have span : Submodule.span K (Set.range R.row) = Submodule.span K (Set.range A.row) := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨r i,rfl⟩
    · rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row]
      have : C.rank ≤ R.rank := R.rank_submatrix_le id c
      rwa [rank_of_isUnit C ((isUnit_iff_isUnit_det C).mpr unit), Fintype.card_fin] at this
  have row (i : m) : ∃ f : Fin A.rank → K, ∑ j, f j • R.row j = A.row i := by
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose f hf using row
  let B := Matrix.of f
  have recov : B * R = A := by
    ext i j
    have e := congrFun (hf i) j
    rw [Finset.sum_apply] at e
    exact e
  refine ⟨B, ?_, recov⟩
  have t : B.submatrix r id * C = C := congrArg (·.submatrix r c) recov
  rw [← C.mul_nonsing_inv_cancel_right (B.submatrix r id) unit, t, mul_nonsing_inv _ unit]

/-- Factor through rank by a submatrix and an entrywise bounded reconstruction map. -/
theorem factor (A : Matrix m n K) (v : AbsoluteValue K ℝ) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n), (A.submatrix r c).det ≠ 0 ∧
    ∃ B : Matrix m (Fin A.rank) K, B.submatrix r id = 1 ∧ B * A.submatrix r id = A ∧
    ∀ i j, v (B i j) ≤ 1 := by
  obtain ⟨r₀, c, h₀⟩ := exists_minor A
  have := Nonempty.intro r₀
  obtain ⟨r, hr⟩ := Finite.exists_max (fun r => v (A.submatrix r c).det)
  have hp := (v.pos h₀).trans_le (hr r₀)
  have h := v.pos_iff.mp hp
  obtain ⟨B,s,b⟩ := reconstruct A h
  refine ⟨r,c,h,B,s,b,?_⟩
  intro i j
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul, ← v.map_mul]
  change v (B i j • _) ≤ _
  rw [← det_updateRow_sum]
  suffices (A.submatrix r c).updateRow j (∑ k, B i k • (A.submatrix r c) k) =
      A.submatrix (Function.update r j i) c by rw [this]; exact hr _
  ext k l
  by_cases e : k = j
  · subst k
    rw [updateRow_self, Finset.sum_apply, submatrix_apply, Function.update_self]
    exact congrFun (congrArg (· i) b) (c l)
  · rw [updateRow_ne e, submatrix_apply, submatrix_apply, Function.update_of_ne e]

variable (v : AbsoluteValue K ℝ) (t : K)

omit [Fintype m] [Fintype n]

private lemma drop {s : ℕ} (A : Matrix m n K) (r : Fin s → m) (c : Fin s → n)
    (h : (A.submatrix r c).det ≠ 0) :
    ∃ k, k ≤ s ∧ ∃ (r' : Fin k → m) (c' : Fin k → n),
      (A.submatrix r' c').det ≠ 0 ∧
      (∀ i j, v ((t • (A.submatrix r' c')⁻¹) i j) ≤ 1) ∧
      v (A.submatrix r c).det ≤ v t ^ (s-k) * v (A.submatrix r' c').det := by
  induction s with
  | zero =>
    exact ⟨0, le_rfl, r, c, h, fun i => Fin.elim0 i, by simp⟩
  | succ s ih =>
    by_cases tiny : ∀ i j, v ((t • (A.submatrix r c)⁻¹) i j) ≤ 1
    · exact ⟨_, le_rfl, r, c, h, tiny, by simp⟩
    push Not at tiny
    obtain ⟨i, j, hij⟩ := tiny
    let r₀ := r ∘ j.succAbove
    let c₀ := c ∘ i.succAbove
    let d := (A.submatrix r₀ c₀).det
    have hlt : v (A.submatrix r c).det < v t * v d := by
      replace hij := mul_lt_mul_of_pos_left hij (v.pos h)
      rw [mul_one, ← v.map_mul, Matrix.smul_apply, smul_eq_mul, Matrix.inv_def,
        Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, mul_left_comm,
        mul_inv_cancel_left₀ h] at hij
      rw [adjugate_fin_succ_eq_det_submatrix, v.map_mul, v.map_mul, v.map_pow, v.map_neg,
        v.map_one, one_pow, one_mul] at hij
      exact hij
    have hd : d ≠ 0 :=
      v.pos_iff.mp (pos_of_mul_pos_right ((v.pos h).trans hlt) (v.nonneg t))
    obtain ⟨k, hk, r', c', h', b, hb⟩ := ih r₀ c₀ hd
    refine ⟨k, by omega, r', c', h', b, hlt.le.trans ?_⟩
    rw [show s+1-k = (s-k)+1 by omega, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (v.nonneg t)

theorem thin {s : ℕ} (A : Matrix m n K) (r : Fin s → m) (c : Fin s → n)
    (h : (A.submatrix r c).det ≠ 0)
    (hint : ∀ {k : ℕ} (i : Fin k → m) (j : Fin k → n), v (A.submatrix i j).det ≤ 1) :
    ∃ k, k ≤ s ∧ v (A.submatrix r c).det ≤ v t ^ (s-k) ∧
      ∃ (r' : Fin k → m) (c' : Fin k → n) (S : Matrix (Fin k) (Fin k) K),
       A.submatrix r' c' * S = t • 1 ∧ (∀ i j, v (S i j) ≤ 1) := by
  obtain ⟨k, hk, r', c', hne, b, hb⟩ := drop v t A r c h
  refine ⟨k, hk, hb.trans ?_, r', c', _, ?_, b⟩
  · exact mul_le_of_le_one_right (pow_nonneg (v.nonneg t) _) (hint ..)
  · rw [mul_smul_comm, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hne)]

end OAI.NumberTheory.BSD.C04.Minor

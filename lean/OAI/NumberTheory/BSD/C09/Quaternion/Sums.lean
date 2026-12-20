module
public import OAI.NumberTheory.BSD.C09.Quaternion.Defs

/-!
# Rank-one decomposition and inner product duality for quaternion PSD forms
-/

public section
set_option autoImplicit false

open scoped Matrix Matrix.Norms.Frobenius Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD.QHerm

variable {ι : Type*} [Fintype ι] {A B C : QHerm ι} {x : QCol ι}

lemma eval_eq_zero_iff (hA : 0 ≤ A) : A.eval x = 0 ↔ A.m * x = 0 := by
  refine ⟨fun h => ?_, fun e => by rw [eval_eq_inner, e, inner_zero_right]⟩
  apply ext_inner_left ℝ
  intro y
  rw [inner_zero_right]
  by_contra hne
  have pos (t : ℝ) : 0 ≤ A.eval y + t * (2 * ⟪y, A.m * x⟫) := by
    have := nonneg_iff.mp hA (y + t • x)
    rw [eval_add_vec, eval_eq_inner _ (t • x), Matrix.mul_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      ← eval_eq_inner, h] at this
    linarith
  have := pos ((-1 - A.eval y) / (2 * ⟪y, A.m * x⟫))
  rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hne)] at this
  linarith

private lemma unit_eq (hx : A.eval x = 1) : (A.m * x)ᴴ * x = 1 := by
  rw [Matrix.conjTranspose_mul, herm]
  ext ⟨⟩ ⟨⟩ : 1
  rw [← coe_eval, hx, Matrix.one_apply_eq]
  exact Quaternion.coe_one

/-- Subtract an outer product after normalizing a pivot. -/
lemma extract_rankOne (hA : 0 ≤ A) (hx : A.eval x = 1) :
    rankOne (A.m * x) ≤ A := by
  intro y
  let z := (A.m * x)ᴴ * y
  have orth : (A.m * x)ᴴ * (y - x * z) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, unit_eq hx, Matrix.one_mul, sub_eq_zero]
  have m : A.m * (y - x * z) = A.m * y - (rankOne (A.m * x)).m * y := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, rankOne_m, Matrix.mul_assoc (A.m * x)]
  have := nonneg_iff.mp hA (y - x * z)
  rw [eval_eq_inner, inner_sub_left, Matrix.qInner_mul_left,
    ← Matrix.mul_assoc xᴴ, ← show (A.m * x)ᴴ = xᴴ * A.m by simp, orth,
    inner_zero_right, sub_zero, m, inner_sub_right] at this
  exact sub_nonneg.mp this

omit [Fintype ι] in
private lemma zero_rank : rankOne (0 : QCol ι) = 0 := by
  apply m_injective; simp

private lemma pivot (hA : 0 ≤ A) (x : QCol ι) :
    ∃ z : QCol ι, 0 ≤ A - rankOne z ∧ (A - rankOne z).m * x = 0 ∧
      ∀ y : QCol ι, A.m * y = 0 → (A - rankOne z).m * y = 0 := by
  rcases (nonneg_iff.mp hA x).eq_or_lt with hv|hv
  · refine ⟨0, ?_⟩
    rw [zero_rank, sub_zero]
    exact ⟨hA, (eval_eq_zero_iff hA).mp hv.symm, fun _ => id⟩
  let t := Real.sqrt (A.eval x)
  have ht : 0 < t := Real.sqrt_pos.mpr hv
  let u := t⁻¹ • x
  have hu : A.eval u = 1 := by
    rw [eval_eq_inner, real_inner_smul_left, Matrix.mul_smul, real_inner_smul_right, ← eval_eq_inner]
    field_simp
    exact (Real.sq_sqrt hv.le).symm
  refine ⟨A.m * u, sub_nonneg.mpr (extract_rankOne hA hu), ?_, ?_⟩
  · have h : (A - rankOne (A.m * u)).m * u = 0 := by
      rw [sub_m, Matrix.sub_mul, rankOne_m, Matrix.mul_assoc, unit_eq hu, Matrix.mul_one, sub_self]
    conv_lhs => rhs; rw [← smul_inv_smul₀ ht.ne' x]
    rw [Matrix.mul_smul, h, smul_zero]
  · intro y hy
    rw [sub_m, Matrix.sub_mul, rankOne_m, Matrix.mul_assoc, Matrix.conjTranspose_mul, herm,
      Matrix.mul_assoc uᴴ, hy, Matrix.mul_zero, Matrix.mul_zero, sub_self]

private lemma finset_extract [DecidableEq ι] (s : Finset ι) (hA : 0 ≤ A)
    (h : ∀ i ∉ s, A.m * QCol.e i = 0) :
    ∃ v : ι → QCol ι, A = ∑ i ∈ s, rankOne (v i) := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    refine ⟨0, ?_⟩
    rw [Finset.sum_empty]
    apply m_injective
    ext i j : 1
    simpa using congrArg (fun y => y i ()) (h j (by simp))
  | @insert i s hi ih =>
    obtain ⟨z,hz,hzi,hz'⟩ := pivot hA (QCol.e i)
    obtain ⟨v,hv⟩ := ih hz (fun j hj => by
      obtain rfl|hne := eq_or_ne j i
      · exact hzi
      · exact hz' _ (h _ (by simp [hne, hj])))
    refine ⟨fun j => if j = i then z else v j, ?_⟩
    dsimp only
    rw [Finset.sum_insert hi, ite_eq_left rfl, ← sub_eq_iff_eq_add', hv]
    exact Finset.sum_congr rfl fun j hj => by
      have hne : j ≠ i := by rintro rfl; contradiction
      rw [ite_eq_right hne]

/-- Rank-one decomposition by eliminating coordinates. -/
lemma exists_sum_rankOne (hA : 0 ≤ A) :
    ∃ v : ι → QCol ι, A = ∑ i, rankOne (v i) := by
  classical
  exact finset_extract _ hA (by simp)

lemma inner_nonneg (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ ⟪A, B⟫ := by
  obtain ⟨v,rfl⟩ := exists_sum_rankOne hB
  simp only [inner_sum, inner_rankOne]
  exact Finset.sum_nonneg fun _ _ => nonneg_iff.mp hA _

lemma inner_le_left (h : A ≤ B) (hC : 0 ≤ C) : ⟪A, C⟫ ≤ ⟪B, C⟫ := by
  simpa only [inner_sub_left, sub_nonneg] using inner_nonneg (sub_nonneg.mpr h) hC

lemma inner_le_right (hA : 0 ≤ A) (h : B ≤ C) : ⟪A, B⟫ ≤ ⟪A, C⟫ := by
  simpa only [inner_sub_right, sub_nonneg] using inner_nonneg hA (sub_nonneg.mpr h)

lemma PD.inner_pos (hA : A.PD) (hB : 0 ≤ B) (hne : B ≠ 0) : 0 < ⟪A, B⟫ := by
  obtain ⟨v,rfl⟩ := exists_sum_rankOne hB
  have : ∃ i, v i ≠ 0 := by
    by_contra! h; simp [h, zero_rank] at hne
  obtain ⟨i,hi⟩ := this
  simp only [inner_sum, inner_rankOne]
  exact Finset.sum_pos' (fun _ _ => nonneg_iff.mp hA.nonneg _) ⟨i, Finset.mem_univ _, hA _ hi⟩

/-- Pairing with a PD form bounds the norm on the PSD cone. -/
lemma PD.norm_le_inner (hA : A.PD) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : QHerm ι, 0 ≤ X → ‖X‖ ≤ c * ⟪A, X⟫ := by
  let S : Set (QHerm ι) := (Metric.sphere 0 1) ∩ (Set.Ici 0)
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right isClosed_Ici
  obtain ⟨ε,hε,h⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ S, ε ≤ ⟪A,X⟫ := by
    by_cases h : S.Nonempty
    · obtain ⟨X,hX,hX'⟩ := hS.exists_isMinOn h
        ((continuous_const.inner continuous_id' : Continuous (fun X => ⟪A,X⟫)).continuousOn)
      have hne : X ≠ 0 := by
        intro e
        simpa [e] using hX.1
      exact ⟨_,hA.inner_pos hX.2 hne, fun Y hY => hX' hY⟩
    · exact ⟨1,one_pos, fun X hX => (h ⟨X,hX⟩).elim⟩
  refine ⟨ε⁻¹, by positivity, ?_⟩
  intro X hX
  by_cases hne : X = 0
  · simp [hne]
  have hn := norm_pos_iff.mpr hne
  have hh := h (‖X‖⁻¹ • X)
    ⟨by simp [norm_smul, hn.ne'], smul_nonneg (by positivity) hX⟩
  rw [real_inner_smul_right, le_inv_mul_iff₀ hn] at hh
  rwa [le_inv_mul_iff₀ hε, mul_comm ε]

/-- Slices cut off from an order ideal by a PD supporting functional
are compact. Applied with X = d of a regular cut, C a global upper bound. -/
lemma PD.isCompact_cut (hA : A.PD) (C : QHerm ι) (r : ℝ) :
    IsCompact {X : QHerm ι | X ≤ C ∧ r ≤ ⟪X, A⟫} := by
  obtain ⟨c,hc,h⟩ := hA.norm_le_inner
  refine (isCompact_closedBall C (c * (⟪C,A⟫ - r))).of_isClosed_subset ?_ ?_
  · change IsClosed (Set.Iic C ∩ {X | r ≤ ⟪X,A⟫})
    exact isClosed_Iic.inter (isClosed_le continuous_const (continuous_id'.inner continuous_const))
  · rintro X ⟨hX, hr⟩
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    apply (h _ (sub_nonneg.mpr hX)).trans
    rw [real_inner_comm (C - X), inner_sub_left]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hr _) hc.le

instance : CompactIccSpace (QHerm ι) := by
  classical
  constructor
  intro A B
  exact (pd_one.isCompact_cut B ⟪A,1⟫).of_isClosed_subset isClosed_Icc
    (fun X h => ⟨h.2, inner_le_left h.1 zero_le_one⟩)

end OAI.NumberTheory.BSD.QHerm

module
public import OAI.NumberTheory.BSD.C04.Herm.Det
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Lines of rank-one direction

The determinant specializes to a linear polynomial; for `delta`, a positive part.
The zero-crossing controls order and is encoded by `span`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.Herm

open scoped Matrix

variable {ι κ R : Type*} [Field R] [StarRing R]
variable {A B : Herm ι R} {v : ι → R}

section CS

variable [PartialOrder R] [StarOrderedRing R]

theorem entry_bound (h : 0 ≤ A) (i j) : star (A i j) * A i j ≤ A i i * A j j := by
  let f : Fin 2 → ι := fun k => if k = 0 then i else j
  have hp := det_nonneg (res_nonneg h f)
  rw [det_eq, Matrix.det_fin_two, sub_nonneg] at hp
  rw [mul_comm, swap]
  exact hp

theorem quad_CS [Fintype ι] (h : 0 ≤ A) (x y : ι → R) :
    star (star x ⬝ᵥ A.mat *ᵥ y) * (star x ⬝ᵥ A.mat *ᵥ y) ≤ A.quad x * A.quad y := by
  let v : Bool → ι → R | false => x | true => y
  let M : Matrix Bool ι R := Matrix.of fun i => star (v i)
  have e i j : A.push M i j = star (v i) ⬝ᵥ A.mat *ᵥ (v j) := by
    rw [mat_push, Matrix.mul_assoc]
    simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hp := entry_bound (push_nonneg h M) false true
  rw [e, e, e] at hp
  rw [quad_eq, quad_eq]
  exact hp

theorem PD.quad_CS [Fintype ι] (h : A.PD) (x y : ι → R) :
    (outer y).quad x ≤ A.quad x * A⁻¹.quad y := by
  classical
  have hp := Herm.quad_CS h.nonneg (A⁻¹.mat *ᵥ y) x
  have e (z : ι → R) : star (A⁻¹.mat *ᵥ y) ⬝ᵥ A.mat *ᵥ z = star y ⬝ᵥ z := by
    rw [Matrix.star_mulVec, conjTranspose_mat, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        mat_inv_mul h.isUnit_det, Matrix.one_mulVec]
  rw [e, quad_eq, e, mul_comm _ (A.quad x)] at hp
  rw [quad_outer, A⁻¹.quad_eq]
  exact hp

variable [Finite ι] [TrivialStar R]

theorem outer_le_trace (v : ι → R) : outer v ≤ (outer v).trace • (1 : Herm ι R) := by
  let := Fintype.ofFinite ι
  apply le_iff_quad.mpr
  intro x
  have h := pd_one.quad_CS x v
  rw [Herm.inv_one, quad_one v, dotProduct_comm, mul_comm] at h
  rw [trace_outer, quad_smul]
  exact h

theorem le_trace_smul_one (h : 0 ≤ A) : A ≤ A.trace • (1 : Herm ι R) := by
  let := Fintype.ofFinite ι
  obtain ⟨d,v,hd,rfl⟩ := exists_eq_sum_outer h
  rw [trace_sum, Finset.sum_smul]
  exact Finset.sum_le_sum fun i _ => by
    rw [trace_smul, smul_assoc]
    exact smul_le_smul_of_nonneg_left (outer_le_trace _) (hd i)

theorem PD.span_le (h : A.PD) (v : ι → R) : A.span v • outer v ≤ A := by
  let := Fintype.ofFinite ι
  obtain rfl | hv := eq_or_ne v 0
  · rw [outer_zero, smul_zero]
    exact h.nonneg
  apply le_iff_quad.mpr
  intro x
  rw [quad_smul, smul_eq_mul, mul_comm]
  refine (mul_le_mul_of_nonneg_right (h.quad_CS x v) (h.span_pos hv).le).trans_eq ?_
  rw [mul_assoc, span, mul_inv_cancel₀ (h.inv.quad_pos hv).ne', mul_one]

end CS

variable [TrivialStar R] [Finite ι]

theorem det_add_outer (h : IsUnit A.det) (t : R) (v : ι → R) :
    (A + t • outer v).det = A.det * (1 + t * A⁻¹.quad v) := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq] at h
  have e : (t • outer v).mat =
      Matrix.replicateCol Unit v * Matrix.replicateRow Unit (t • star v) := by
    rw [mat_smul, mat_outer, ← Matrix.vecMulVec_smul]
    ext
    rw [Matrix.mul_apply, Fintype.sum_unique]
    rfl
  rw [det_eq, mat_add, e, Matrix.det_add_replicateCol_mul_replicateRow h, Matrix.det_unique (1+_),
      Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc, det_eq, quad_eq, mat_inv,
      ← smul_eq_mul t, ← smul_dotProduct]
  rfl

section
variable [PartialOrder R] [StarOrderedRing R]

theorem PD.det_add_outer (h : A.PD) (t : R) (hv : v ≠ 0) :
    (A + t • outer v).det = (A.det / A.span v) * (A.span v + t) := by
  rw [Herm.det_add_outer h.isUnit_det, mul_add, mul_add, div_mul_cancel₀ _ (h.span_pos hv).ne',
    mul_one, span, div_inv_eq_mul, mul_assoc, mul_comm t]

omit [TrivialStar R] in
theorem PD.det_slope_pos (h : A.PD) (hv : v ≠ 0) : 0 < A.det / A.span v := by
  rw [span, div_inv_eq_mul]
  exact mul_pos h.det_pos (h.inv.quad_pos hv)

theorem PD.add_outer_nonneg (h : A.PD) (hv : v ≠ 0) {t : R} :
    0 ≤ A + t • outer v ↔ 0 ≤ A.span v + t := by
  constructor
  · intro k
    have e := det_nonneg k
    rw [h.det_add_outer _ hv] at e
    have hd := h.det_slope_pos hv
    have := mul_nonneg (star_inv_pos hd).le e
    rwa [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul] at this
  · intro k
    have := smul_nonneg k (outer_nonneg v)
    rw [add_smul] at this
    exact this.trans (add_le_add_left (h.span_le v) _)

theorem PD.outer_le_iff (h : A.PD) (hv : v ≠ 0) {t : R} :
    t • outer v ≤ A ↔ t ≤ A.span v := by
  rw [← sub_nonneg, sub_eq_add_neg, ← neg_smul, h.add_outer_nonneg hv,
    ← sub_eq_add_neg, sub_nonneg]

theorem PD.pd_add_outer (h : A.PD) (hv : v ≠ 0) {t : R} :
    (A + t • outer v).PD ↔ 0 < A.span v + t := by
  rw [pd_iff_nonneg_det, h.add_outer_nonneg hv, h.det_add_outer _ hv]
  simp [(h.det_slope_pos hv).ne', lt_iff_le_and_ne, eq_comm]

theorem PD.pd_sub_outer (h : A.PD) (hv : v ≠ 0) {t : R} :
    (A - t • outer v).PD ↔ t < A.span v := by
  rw [sub_eq_add_neg, ← neg_smul, h.pd_add_outer hv, ← sub_eq_add_neg, sub_pos]

theorem PD.span_add_outer (h : A.PD) (hv : v ≠ 0) {t : R} (k : (A + t • outer v).PD) :
    (A + t • outer v).span v = A.span v + t := by
  apply eq_of_forall_le_iff
  intro x
  rw [← k.outer_le_iff hv, ← sub_le_iff_le_add, ← sub_smul,
      h.outer_le_iff hv, sub_le_iff_le_add]

theorem PD.span_sub_outer (h : A.PD) (hv : v ≠ 0) {t : R} (k : (A - t • outer v).PD) :
    (A - t • outer v).span v = A.span v - t := by
  rw [sub_eq_add_neg, ← neg_smul] at k ⊢
  rw [h.span_add_outer hv k, sub_eq_add_neg]

theorem PD.span_mono (h : A.PD) (k : A ≤ B) (v : ι → R) : A.span v ≤ B.span v := by
  obtain rfl | hv := eq_or_ne v 0
  · simp [span, quad_zero_vec]
  exact ((h.mono k).outer_le_iff hv).mp ((h.span_le v).trans k)

theorem PD.inv_antitone (h : A.PD) (k : A ≤ B) : B⁻¹ ≤ A⁻¹ := by
  refine le_iff_quad.mpr fun v => ?_
  obtain rfl | hv := eq_or_ne v 0
  · simp [quad_zero_vec]
  have ha := h.inv.quad_pos hv
  have hb := (h.mono k).inv.quad_pos hv
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.span_mono k v) ha.le) hb.le
  rwa [span, span, mul_inv_cancel₀ ha.ne', one_mul, mul_assoc,
    inv_mul_cancel₀ hb.ne', mul_one] at this

end

section
variable [PartialOrder R] [StarOrderedRing R]

private theorem det_step (h : A.PD) {t : R} (ht : 0 ≤ t) (v : ι → R) :
    A = A + t • outer v ∨ A.det < (A + t • outer v).det := by
  obtain rfl | hv := eq_or_ne v 0
  · simp [outer_zero]
  obtain rfl | ht := ht.eq_or_lt
  · simp
  right
  rw [h.det_add_outer _ hv, mul_add, div_mul_cancel₀ _ (h.span_pos hv).ne']
  exact lt_add_of_pos_right _ (mul_pos (h.det_slope_pos hv) ht)

private theorem det_sum_step (h : A.PD) {I : Type*} (s : Finset I) (d : I → R)
    (v : I → ι → R) (hd : ∀ i, 0 ≤ d i) (e : B = A + ∑ i ∈ s, d i • outer (v i)) :
    A = B ∨ A.det < B.det := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty => simp [e]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_assoc] at e
    have k := ih (h.add_nonneg (smul_nonneg (hd i) (outer_nonneg (v i)))) e
    rcases det_step h (hd i) (v i) with ee | lt
    · rwa [← ee] at k
    · exact .inr (k.elim (fun he => lt.trans_eq (congrArg det he)) lt.trans)

theorem PD.det_lt (h : A.PD) (k : A < B) : A.det < B.det := by
  let := Fintype.ofFinite ι
  obtain ⟨d, v, hd, e⟩ := exists_eq_sum_outer (sub_nonneg.mpr k.le)
  exact (det_sum_step h Finset.univ d v hd (by rw [← e, add_sub_cancel])).resolve_left k.ne

theorem PD.delta_lt (h : A.PD) (k : A < B) : A.delta < B.delta := by
  rw [h.delta, (h.mono k.le).delta]
  exact h.det_lt k

theorem delta_lt (k : A < B) (h : B.PD) : A.delta < B.delta := by
  by_cases ha : A.PD
  · exact ha.delta_lt k
  rw [delta_of_not ha]
  exact h.delta_pos

theorem delta_mono : Monotone (delta : Herm ι R → R) := by
  intro A B k
  obtain rfl | k := k.eq_or_lt
  · exact le_rfl
  by_cases ha : A.PD
  · exact (ha.delta_lt k).le
  rw [delta_of_not ha]
  exact delta_nonneg B

theorem det_mono (h : 0 ≤ A) (k : A ≤ B) : A.det ≤ B.det := by
  rw [← delta_of_nonneg h, ← delta_of_nonneg (h.trans k)]
  exact delta_mono k

end

variable [LinearOrder R] [StarOrderedRing R]

theorem PD.delta_add_outer (h : A.PD) (hv : v ≠ 0) (t : R) :
    (A + t • outer v).delta = (A.delta / A.span v) * max (A.span v + t) 0 := by
  by_cases k : (A + t • outer v).PD
  · rw [k.delta, h.delta, h.det_add_outer _ hv, max_eq_left ((h.pd_add_outer hv).mp k).le]
  rw [delta_of_not k, max_eq_right (not_lt.mp ((h.pd_add_outer hv).not.mp k)), mul_zero]

theorem PD.delta_sub_outer (h : A.PD) (hv : v ≠ 0) (t : R) :
    (A - t • outer v).delta = (A.delta / A.span v) * max (A.span v - t) 0 := by
  rw [sub_eq_add_neg, ← neg_smul, h.delta_add_outer hv, sub_eq_add_neg]

theorem exists_delta_add_outer (A : Herm ι R) (hv : v ≠ 0) :
    ∃ a c : R, 0 ≤ c ∧ ∀ t : R, (A + t • outer v).delta = c * max (a + t) 0 := by
  by_cases h : ∃ s : R, (A + s • outer v).PD
  · obtain ⟨s, h⟩ := h
    refine ⟨(A + s • outer v).span v - s, _, div_nonneg (delta_nonneg (A + s • outer v))
      (h.span_pos hv).le, fun t => ?_⟩
    have e := h.delta_add_outer hv (t-s)
    rw [add_assoc, ← add_smul, add_sub_cancel, ← add_sub_assoc, add_sub_right_comm] at e
    exact e
  exact ⟨0,0, le_rfl, fun _ => by rw [zero_mul, delta_of_not (not_exists.mp h _)]⟩

end OAI.NumberTheory.BSD.Herm

module
public import OAI.NumberTheory.BSD.C04.Herm.Order

/-!
# Positive semidefinite matrices over star-ordered fields

Diagonalization by congruence (including for degenerate forms).
Determinant positivity, extension of scalars and related facts.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.Herm

open scoped Matrix

variable {ι κ R : Type*} [Field R] [StarRing R]
variable {A B : Herm ι R}

section

variable [Fintype ι]

theorem star_pair (A : Herm ι R) (x y : ι → R) :
    star (star x ⬝ᵥ A.mat *ᵥ y) = star y ⬝ᵥ A.mat *ᵥ x := by
  rw [Matrix.star_dotProduct x, star_star, Matrix.star_mulVec, conjTranspose_mat,
    Matrix.dotProduct_mulVec]

theorem quad_add_vec (A : Herm ι R) (x y : ι → R) :
    A.quad (x+y) =
      A.quad x + (star x ⬝ᵥ A.mat *ᵥ y) + star (star x ⬝ᵥ A.mat *ᵥ y) + A.quad y := by
  rw [star_pair, quad_eq, quad_eq, quad_eq, star_add, Matrix.mulVec_add,
    add_dotProduct, dotProduct_add, dotProduct_add, ← add_assoc]

variable [PartialOrder R] [StarOrderedRing R]

theorem quad_eq_zero_iff (h : 0 ≤ A) {y : ι → R} : A.quad y = 0 ↔ A.mat *ᵥ y = 0 := by
  refine ⟨fun hy => ?_, fun he => by rw [quad_eq, he, dotProduct_zero]⟩
  have e (x : ι → R) : star x ⬝ᵥ A.mat *ᵥ y = 0 := by
    by_contra hne
    let c := -(A.quad x + 1) / (star x ⬝ᵥ A.mat *ᵥ y)
    have hp := quad_nonneg h (x + c • y)
    rw [quad_add_vec, quad_smul_vec, hy, mul_zero, add_zero, Matrix.mulVec_smul,
      dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hne,
      star_neg, star_add, star_quad, star_one] at hp

    exact (add_neg_of_neg_of_nonpos
      (by rw [← sub_eq_add_neg]; exact sub_neg.mpr (lt_add_of_pos_right _ zero_lt_one))
      (neg_nonpos.mpr (add_nonneg (quad_nonneg h x) zero_le_one))).not_ge hp
  classical
  ext i
  simpa using e (Pi.single i 1)

end

section
variable [PartialOrder R] [StarOrderedRing R]

theorem zero_of_diag_eq_zero (h : 0 ≤ A) {j} (he : A j j = 0) (i) : A i j = 0 := by
  let f : Bool → ι | true => i | false => j
  have := (quad_eq_zero_iff (res_nonneg h f)).mp ((quad_single (A.res f) false).trans he)
  simpa [Matrix.mulVec_single, f] using congrFun this true

theorem pd_iff_nonneg_det [Finite ι] : A.PD ↔ 0 ≤ A ∧ A.det ≠ 0 := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨fun h => ⟨h.nonneg, h.det_ne_zero⟩, fun ⟨h, hd⟩ =>
    pd_iff_quad.mpr fun v hv => (quad_nonneg h v).lt_of_ne fun e => hv ?_⟩
  have he := (quad_eq_zero_iff h).mp e.symm
  calc
    v = 1 *ᵥ v := by simp
    _ = 0 := by
      rw [← mat_inv_mul (isUnit_iff_ne_zero.mpr hd), ← Matrix.mulVec_mulVec,
        he, Matrix.mulVec_zero]

theorem delta_of_nonneg [Finite ι] (h : 0 ≤ A) : A.delta = A.det := by
  by_cases k : A.PD
  · exact k.delta
  rw [delta_of_not k]
  symm; simpa [pd_iff_nonneg_det, h] using k

theorem trace_pos_iff [Finite ι] (h : 0 ≤ A) : 0 < A.trace ↔ A ≠ 0 := by
  let := Fintype.ofFinite ι
  refine ⟨fun k he => k.ne' (he ▸ trace_zero), fun k => (trace_nonneg h).lt_of_ne fun e => k ?_⟩
  rw [trace_eq, Matrix.trace] at e
  have hd := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => diag_nonneg h i)).mp e.symm
  ext i j
  exact zero_of_diag_eq_zero h (hd j (Finset.mem_univ j)) i

theorem trace_strictMono [Finite ι] : StrictMono (trace : Herm ι R → R) := by
  intro A B h
  rw [← sub_pos, ← trace_sub, trace_pos_iff (sub_nonneg.mpr h.le)]
  exact sub_ne_zero.mpr h.ne'

end

section Shear

variable [Fintype ι] [DecidableEq ι]

private def shear (j : ι) (v : ι → R) : Matrix ι ι R :=
  1 + Matrix.vecMulVec v (Pi.single j 1)

omit [StarRing R] in
private theorem shear_unit (j : ι) (v : ι → R) (h : v j = 0) : IsUnit (shear j v) := by
  apply IsUnit.of_mul_eq_one (1 - Matrix.vecMulVec v (Pi.single j 1))
  simp [shear, mul_sub, add_mul, Matrix.vecMulVec_mul_vecMulVec, h]

private theorem push_shear (A : Herm ι R) (j : ι) (v : ι → R) (i k : ι) :
    A.push (shear j v) i k =
    A i k + v i * A j k + (A i j + v i * A j j) * star (v k) := by
  rw [mat_push, shear, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
    Matrix.conjTranspose_vecMulVec, Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec,
    Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul]
  simp [Matrix.vecMulVec_apply]

variable [PartialOrder R] [StarOrderedRing R]

private theorem eliminate (h : 0 ≤ A) (s : Finset ι) :
    ∃ M : Matrix ι ι R, IsUnit M ∧ ∀ k ∈ s, ∀ i, i ≠ k → A.push M i k = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, isUnit_one, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨M, hM, he⟩ := ih
    let B := A.push M
    have hp : 0 ≤ B := push_nonneg h M
    let v := fun i => if i = j then 0 else -(B i j) / B j j
    have hv : v j = 0 := ite_eq_left rfl
    refine ⟨shear j v * M, (shear_unit _ _ hv).mul hM, ?_⟩
    rw [← push_push]
    intro k hk i hi
    rw [push_shear]
    change B i k + v i * B j k + (B i j + v i * B j j) * star (v k) = 0
    rcases Finset.mem_insert.mp hk with rfl | hk
    · rw [hv, star_zero, mul_zero, add_zero]
      by_cases h0 : B k k = 0
      · rw [zero_of_diag_eq_zero hp h0 i, h0, mul_zero, add_zero]
      rw [show v i = _ from ite_eq_right hi, div_mul_cancel₀ _ h0, add_neg_cancel]
    · have hjk : j ≠ k := by rintro rfl; exact hj hk
      have hjk' : B j k = 0 := he k hk j hjk
      have : v k = 0 := by simp [v, ← B.swap j k, hjk']
      rw [this, star_zero, mul_zero, hjk', mul_zero, add_zero, add_zero]
      exact he k hk i hi

/-- Positive semidefinite Hermitian matrices are congruent to nonnegative diagonals. -/
theorem exists_eq_push_diag' (h : 0 ≤ A) :
    ∃ (M : Matrix ι ι R) (B : Herm ι R) (d : ι → R), IsUnit M ∧
      (∀ i, 0 ≤ d i) ∧ B.mat = Matrix.diagonal d ∧ A = B.push M := by
  obtain ⟨P, hP, he⟩ := eliminate h Finset.univ
  obtain ⟨Q, rfl⟩ := hP
  refine ⟨↑Q⁻¹, A.push ↑Q, fun i => A.push ↑Q i i, Units.isUnit _,
    fun i => diag_nonneg (push_nonneg h _) i, ?_, ?_⟩
  · ext i k
    rw [Matrix.diagonal_apply]
    split
    · subst k; rfl
    · exact he k (Finset.mem_univ _) i ‹_›
  · rw [push_push, Units.inv_mul, push_one]

theorem exists_eq_push_diag [TrivialStar R] (h : 0 ≤ A) :
    ∃ (M : Matrix ι ι R) (d : ι → R), IsUnit M ∧ (∀ i, 0 ≤ d i) ∧ A = (diag d).push M := by
  obtain ⟨M, B, d, hM, hd, hB, rfl⟩ := exists_eq_push_diag' h
  obtain rfl : B = diag d := mat_injective (by rw [mat_diag, hB])
  exact ⟨M, d, hM, hd, rfl⟩

theorem PD.exists_eq_push_diag [TrivialStar R] (h : A.PD) :
    ∃ (M : Matrix ι ι R) (d : ι → R), IsUnit M ∧ (∀ i, 0 < d i) ∧ A = (diag d).push M := by
  obtain ⟨M, d, hM, _, rfl⟩ := Herm.exists_eq_push_diag h.nonneg
  exact ⟨M, d, hM, pd_diag_iff.mp ((pd_push_iff hM).mp h), rfl⟩

end Shear

section
variable [PartialOrder R] [StarOrderedRing R]

theorem exists_eq_sum_outer [Fintype ι] [TrivialStar R] (h : 0 ≤ A) :
    ∃ (d : ι → R) (v : ι → ι → R), (∀ i, 0 ≤ d i) ∧ A = ∑ i, d i • outer (v i) := by
  classical
  obtain ⟨M, d, _, hd, rfl⟩ := exists_eq_push_diag h
  exact ⟨d, M.col, hd, push_diag M d⟩

section
variable [Finite ι]

theorem det_nonneg (h : 0 ≤ A) : 0 ≤ A.det := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨M, B, d, _, hd, hB, rfl⟩ := exists_eq_push_diag' h
  rw [det_push, det_eq, hB, Matrix.det_diagonal]
  exact mul_nonneg (star_mul_self_nonneg _) (Finset.prod_nonneg fun i _ => hd i)

theorem PD.det_pos (h : A.PD) : 0 < A.det :=
  (det_nonneg h.nonneg).lt_of_ne h.det_ne_zero.symm

theorem PD.delta_pos (h : A.PD) : 0 < A.delta := h.delta.symm ▸ h.det_pos

theorem delta_pos_iff : 0 < A.delta ↔ A.PD :=
  ⟨fun h => delta_ne_zero_iff.mp h.ne', fun h => h.delta_pos⟩

theorem delta_nonneg (A : Herm ι R) : 0 ≤ A.delta := by
  by_cases h : A.PD
  · exact h.delta_pos.le
  · exact (delta_of_not h).ge

end

section Trace
variable [Fintype ι]

theorem trace_mul_nonneg (h : 0 ≤ A) (k : 0 ≤ B) :
    0 ≤ (A.mat * B.mat).trace := by
  classical
  obtain ⟨M, C, d, _, hd, hC, rfl⟩ := exists_eq_push_diag' k
  rw [mat_push, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
      ← Matrix.mul_assoc]
  have e : (A.push Mᴴ).mat = Mᴴ * A.mat * M := by simp
  simp only [← e, hC, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_diagonal]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (diag_nonneg (push_nonneg h _) i) (hd i)

theorem nonneg_iff_trace_mul :
    0 ≤ A ↔ ∀ B : Herm ι R, 0 ≤ B → 0 ≤ (A.mat * B.mat).trace :=
  ⟨fun h _ k => trace_mul_nonneg h k,
   fun h => nonneg_iff_quad.mpr fun v => trace_mul_outer A v ▸ h _ (outer_nonneg v)⟩

end Trace

/-! ## Change of coefficients -/

variable (T : Type*) [Ring T] [StarRing T] [PartialOrder T] [StarOrderedRing T]
  [Algebra R T] [StarModule R T]

private theorem cast_nonneg_aux [Fintype ι] (h : 0 ≤ A) : 0 ≤ A.cast T := by
  classical
  obtain ⟨M, B, d, _, hd, hB, rfl⟩ := exists_eq_push_diag' h
  rw [cast_push]
  refine push_nonneg ?_ _
  rw [nonneg_iff, mat_cast, hB, Matrix.diagonal_map (map_zero _), Matrix.posSemidef_diagonal_iff]
  exact fun i => (map_zero _).symm.trans_le (Herm.algebraMap_monotone R T (hd i))

theorem cast_nonneg (h : 0 ≤ A) : 0 ≤ A.cast T :=
  nonneg_iff_res_finset.mpr fun _ => by rw [← cast_res]; exact cast_nonneg_aux T (res_nonneg h _)

theorem cast_mono : Monotone (cast T : Herm ι R → _) := by
  intro A B h
  rw [← sub_nonneg, ← cast_sub]
  exact cast_nonneg T (sub_nonneg.mpr h)

variable [Nontrivial T] [NoZeroDivisors T]

private theorem cast_pd_aux [Fintype ι] (h : A.PD) : (A.cast T).PD := by
  classical
  obtain ⟨M, B, d, hM, _, hB, rfl⟩ := exists_eq_push_diag' h.nonneg
  rw [pd_push_iff hM, pd_iff, hB, Matrix.posDef_diagonal_iff] at h
  have hM' : IsUnit (M.map (algebraMap R T)) := hM.map (algebraMap R T).mapMatrix
  rw [cast_push, pd_push_iff hM', pd_iff, mat_cast, hB, Matrix.diagonal_map (map_zero _),
    Matrix.posDef_diagonal_iff]
  exact fun i => (map_zero _).symm.trans_lt (Herm.algebraMap_strictMono R T (h i))

theorem PD.cast (h : A.PD) : (A.cast T).PD :=
  pd_iff_res_finset.mpr fun _ => by rw [← cast_res]; exact cast_pd_aux T (h.res Subtype.val_injective)

end

variable [LinearOrder R] [StarOrderedRing R] {T : Type*}

section
variable [Ring T] [StarRing T] [PartialOrder T] [StarOrderedRing T]
  [Algebra R T] [StarModule R T] [Nontrivial T]

theorem cast_nonneg_iff : 0 ≤ A.cast T ↔ 0 ≤ A := by
  refine ⟨fun h => nonneg_iff_res_finset.mpr fun s => nonneg_iff_quad.mpr fun v => ?_, cast_nonneg T⟩
  apply (Herm.algebraMap_strictMono R T).le_iff_le.mp
  rw [map_zero, ← quad_cast, cast_res]
  exact quad_nonneg (res_nonneg h _) _

theorem cast_le_cast : A.cast T ≤ B.cast T ↔ A ≤ B := by
  rw [← sub_nonneg, ← cast_sub, cast_nonneg_iff, sub_nonneg]

theorem cast_lt_cast : A.cast T < B.cast T ↔ A < B := by
  simp only [lt_iff_le_not_ge, cast_le_cast]

theorem pd_cast_iff [NoZeroDivisors T] : (A.cast T).PD ↔ A.PD := by
  refine ⟨fun h => pd_iff_res_finset.mpr fun s => pd_iff_quad.mpr fun v hv => ?_, PD.cast T⟩
  apply (Herm.algebraMap_strictMono R T).lt_iff_lt.mp
  rw [map_zero, ← quad_cast, cast_res]
  exact (h.res Subtype.val_injective).quad_pos fun he =>
    hv (funext fun i => (algebraMap R T).injective ((congrFun he i).trans (map_zero _).symm))

end

theorem delta_cast (S : Type*) [Field S] [StarRing S] [PartialOrder S] [StarOrderedRing S]
    [Algebra R S] [StarModule R S] [Finite ι] (A : Herm ι R) :
    (A.cast S).delta = algebraMap R S A.delta := by
  by_cases h : A.PD
  · rw [h.delta, (h.cast S).delta, det_cast]
  · rw [delta_of_not h, delta_of_not (pd_cast_iff.not.mpr h), map_zero]

end OAI.NumberTheory.BSD.Herm

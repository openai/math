module
public import OAI.NumberTheory.BSD.C04.Herm.Basic
public import Mathlib.Data.Rat.Star
public import Mathlib.Algebra.Order.Star.Real

/-!
# Order API for Hermitian matrices, basic inverse and determinant identities
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Herm
open scoped Matrix

variable {ι κ S R : Type*}

section
variable [Ring R] [StarRing R] [PartialOrder R] {A B : Herm ι R}

theorem res_mono (h : A ≤ B) (f : κ → ι) : A.res f ≤ B.res f :=
  (le_iff.mp h).submatrix _

theorem PD.res (h : A.PD) {f : κ → ι} (hf : Function.Injective f) :
    (A.res f).PD :=
  (pd_iff.mp h).submatrix hf

omit [PartialOrder R] in
private theorem quad_support (A : Herm ι R) (x : ι →₀ R) :
    (A.res (Subtype.val : x.support → ι)).quad (fun i => x i) =
      x.sum fun i xi => x.sum fun j xj => star xi * A i j * xj := by
  classical
  simp only [quad_eq, mat_res, Matrix.mulVec, dotProduct, Pi.star_apply,
    Matrix.submatrix_apply, Finset.mul_sum, ← mul_assoc, Finsupp.sum,
    ← Finset.attach_eq_univ]
  rw [← Finset.sum_attach x.support]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_attach x.support]

theorem nonneg_iff_res_finset : 0 ≤ A ↔ ∀ s : Finset ι,
    0 ≤ A.res (Subtype.val : s → ι) :=
  ⟨fun h _ => res_nonneg h _, fun h =>
    nonneg_iff.mpr ⟨A.herm, fun x => quad_support A x ▸ quad_nonneg (h _) _⟩⟩

theorem pd_iff_res_finset : A.PD ↔ ∀ s : Finset ι,
    (A.res (Subtype.val : s → ι)).PD := by
  refine ⟨fun h _ => h.res Subtype.val_injective, fun h => ⟨A.herm, ?_⟩⟩
  intro x hx
  rw [← quad_support]
  refine (h _).quad_pos (fun he => hx ?_)
  ext i
  by_cases hi : i ∈ x.support
  · exact congrFun he ⟨i, hi⟩
  · simpa using hi

theorem pd_of_empty [IsEmpty ι] (A : Herm ι R) : A.PD :=
  pd_iff_quad.mpr fun _ h => (h (Subsingleton.elim ..)).elim

theorem PD.diag_pos [Nontrivial R] (h : A.PD) (i) : 0 < A i i :=
  (pd_iff.mp h).diag_pos

theorem PD.ne_zero [Nontrivial R] [Nonempty ι] (h : A.PD) : A ≠ 0 := by
  inhabit ι
  rintro rfl
  exact lt_irrefl _ (h.diag_pos default)

theorem push_nonneg [Finite ι] (h : 0 ≤ A) (M : Matrix κ ι R) :
    0 ≤ A.push M :=
  nonneg_iff_res_finset.mpr fun _ =>
    nonneg_iff_quad.mpr fun _ => by rw [res_push, quad_push]; exact quad_nonneg h _

theorem PD.push [Finite ι] [Fintype κ] (h : A.PD) {M : Matrix κ ι R}
    (hm : Function.Injective Mᴴ.mulVec) : (A.push M).PD :=
  pd_iff_quad.mpr fun _ hv => by
    rw [quad_push]
    exact h.quad_pos ((hm.ne_iff' (Matrix.mulVec_zero _)).mpr hv)

theorem push_nonneg_iff [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} (hm : IsUnit M) :
    0 ≤ A.push M ↔ 0 ≤ A := by
  rw [nonneg_iff, nonneg_iff, mat_push]
  exact Matrix.IsUnit.posSemidef_star_right_conjugate_iff hm

theorem pd_push_iff [Fintype ι] [DecidableEq ι] {M : Matrix ι ι R} (hm : IsUnit M) :
    (A.push M).PD ↔ A.PD := by
  rw [pd_iff, pd_iff, mat_push]
  exact Matrix.IsUnit.posDef_star_right_conjugate_iff hm

section
variable [IsOrderedAddMonoid R]

theorem le_iff_quad [Finite ι] : A ≤ B ↔ ∀ v, A.quad v ≤ B.quad v := by
  rw [← sub_nonneg, nonneg_iff_quad]
  simp only [quad_sub, sub_nonneg]

theorem le_iff_res_finset : A ≤ B ↔ ∀ s : Finset ι,
    A.res (Subtype.val : s → ι) ≤ B.res (Subtype.val : s → ι) := by
  rw [← sub_nonneg, nonneg_iff_res_finset]
  simp only [res_sub, sub_nonneg]

theorem quad_mono [Finite ι] (h : A ≤ B) (v) : A.quad v ≤ B.quad v :=
  le_iff_quad.mp h _

theorem diag_mono (h : A ≤ B) (i) : A i i ≤ B i i :=
  sub_nonneg.mp (diag_nonneg (sub_nonneg.mpr h) i)

theorem push_mono [Finite ι] (h : A ≤ B) (M : Matrix κ ι R) :
    A.push M ≤ B.push M := by
  rw [← sub_nonneg, ← push_sub]
  exact push_nonneg (sub_nonneg.mpr h) _

theorem trace_nonneg [Finite ι] (h : 0 ≤ A) : 0 ≤ A.trace := by
  let := Fintype.ofFinite ι
  rw [trace_eq]
  exact (nonneg_iff.mp h).trace_nonneg

theorem trace_mono [Finite ι] (h : A ≤ B) : A.trace ≤ B.trace := by
  rw [← sub_nonneg, ← trace_sub]
  exact trace_nonneg (sub_nonneg.mpr h)

theorem PD.add_nonneg (h : A.PD) (k : 0 ≤ B) : (A+B).PD :=
  (pd_iff.mp h).add_posSemidef (nonneg_iff.mp k)

theorem PD.nonneg_add (h : A.PD) (k : 0 ≤ B) : (B+A).PD := add_comm A B ▸ h.add_nonneg k

theorem PD.add (h : A.PD) (k : B.PD) : (A+B).PD := h.add_nonneg k.nonneg

theorem PD.mono (h : A.PD) (k : A ≤ B) : B.PD := by simpa using h.nonneg_add (sub_nonneg.mpr k)

theorem PD.trace_pos [Finite ι] [Nonempty ι] [Nontrivial R] (h : A.PD) : 0 < A.trace := by
  let := Fintype.ofFinite ι
  rw [trace_eq]
  exact (pd_iff.mp h).trace_pos

theorem PD.pos [Finite ι] [Nonempty ι] [Nontrivial R] (h : A.PD) : 0 < A :=
  lt_of_le_not_ge h.nonneg fun k => ((trace_mono k).trans_eq trace_zero).not_gt h.trace_pos

end

section
variable [StarOrderedRing R]

instance : ZeroLEOneClass (Herm ι R) where
  zero_le_one := by
    classical
    rw [nonneg_iff, mat_one]
    exact Matrix.PosSemidef.one

theorem outer_nonneg (v : ι → R) : 0 ≤ outer v :=
  nonneg_iff_res_finset.mpr fun _ => by
    rw [res_outer, nonneg_iff, mat_outer]
    exact Matrix.posSemidef_vecMulVec_self_star _

theorem diag_nonneg_iff [TrivialStar R] {d : ι → R} :
    0 ≤ diag d ↔ ∀ i, 0 ≤ d i := by
  classical
  rw [nonneg_iff, mat_diag, Matrix.posSemidef_diagonal_iff]

theorem diag_le_diag [TrivialStar R] {d e : ι → R} :
    diag d ≤ diag e ↔ d ≤ e := by
  rw [← sub_nonneg, ← diag_sub, diag_nonneg_iff]
  exact forall_congr' fun _ => sub_nonneg

variable [NoZeroDivisors R]

theorem outer_pos_iff {v : ι → R} : 0 < outer v ↔ v ≠ 0 := by
  refine ⟨fun h he => ?_, fun hv => lt_of_le_not_ge (outer_nonneg _) fun k => hv ?_⟩
  · rw [he, outer_zero] at h
    exact (lt_irrefl _ h)
  ext i
  have e := (diag_mono k i).antisymm (diag_nonneg (outer_nonneg v) i)
  simpa [outer_apply] using e

theorem pd_one : (1 : Herm ι R).PD := by
  classical
  rw [pd_iff, mat_one]
  exact Matrix.PosDef.one

theorem pd_diag_iff [TrivialStar R] [Nontrivial R] {d : ι → R} :
    (diag d).PD ↔ ∀ i, 0 < d i := by
  classical
  rw [pd_iff, mat_diag, Matrix.posDef_diagonal_iff]

end

variable [StarOrderedRing R]

section
variable [CommRing S] [StarRing S] [PartialOrder S] [StarOrderedRing S]
  [Algebra S R] [StarModule S R]
variable (S R)

theorem scalar_ordered : IsOrderedModule S R := by
  apply IsOrderedModule.of_smul_nonneg
  intro c hc x hx
  rw [StarOrderedRing.nonneg_iff] at hc
  induction hc using AddSubmonoid.closure_induction with
  | mem a h =>
      obtain ⟨b, rfl⟩ := h
      change 0 ≤ (star b * b) • x
      rw [Algebra.smul_def, map_mul, algebraMap_star_comm, mul_assoc, Algebra.commutes, ← mul_assoc]
      exact star_left_conjugate_nonneg hx _
  | zero => simp
  | add _ _ _ _ h k => rw [add_smul]; exact add_nonneg h k

protected theorem algebraMap_monotone : Monotone (algebraMap S R) := by
  let := scalar_ordered S R
  intro a b h
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  exact smul_le_smul_of_nonneg_right h zero_le_one

variable [TrivialStar S]

instance : IsOrderedModule S (Herm ι R) where
  smul_le_smul_of_nonneg_left _ hc _ _ h := by
    let := scalar_ordered S R
    rw [le_iff, ← smul_sub]
    exact (le_iff.mp h).smul hc
  smul_le_smul_of_nonneg_right _ h _ _ hc := by
    let := scalar_ordered S R
    rw [le_iff, ← sub_smul]
    exact (nonneg_iff.mp h).smul (sub_nonneg.mpr hc)

end

variable [Field S] [StarRing S] [PartialOrder S] [StarOrderedRing S]
  [Algebra S R] [StarModule S R]

variable (S R) in
protected theorem algebraMap_strictMono [Nontrivial R] : StrictMono (algebraMap S R) :=
  (Herm.algebraMap_monotone S R).strictMono_of_injective (algebraMap S R).injective

variable [TrivialStar S]

theorem PD.smul {c : S} (h : A.PD) (hc : 0 < c) : (c • A).PD := by
  let := scalar_ordered S R
  exact (pd_iff.mp h).smul hc

omit [TrivialStar S] in
theorem star_inv_pos {c : S} (hc : 0 < c) : 0 < c⁻¹ := by
  have h := star_left_conjugate_nonneg hc.le c⁻¹
  rw [star_inv₀, (IsSelfAdjoint.of_nonneg hc.le).star_eq, inv_mul_cancel₀ hc.ne', one_mul] at h
  exact h.lt_of_ne (inv_ne_zero hc.ne').symm

theorem pd_smul_iff {c : S} (hc : 0 < c) : (c • A).PD ↔ A.PD := by
  refine ⟨fun h => ?_, fun h => h.smul hc⟩
  simpa [inv_smul_smul₀ hc.ne'] using h.smul (star_inv_pos hc)

end

section
variable [CommRing R] [StarRing R]

theorem det_one [Finite ι] : (1 : Herm ι R).det = 1 := by
  classical
  let := Fintype.ofFinite ι
  simp [det_eq]

theorem det_zero [Finite ι] [Nonempty ι] : (0 : Herm ι R).det = 0 := by
  classical
  let := Fintype.ofFinite ι
  simp [det_eq]

theorem det_of_empty [IsEmpty ι] (A : Herm ι R) : A.det = 1 := by
  rw [Subsingleton.elim A 1, det_one]

theorem det_of_unique [Unique ι] (A : Herm ι R) : A.det = A default default := by
  classical
  rw [det_eq, Matrix.det_unique]

theorem det_neg [Finite ι] (A : Herm ι R) : (-A).det = (-1) ^ Nat.card ι * A.det := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq, mat_neg, Matrix.det_neg, Nat.card_eq_fintype_card, det_eq]

theorem det_smul [Finite ι] [TrivialStar R] (c : R) (A : Herm ι R) :
    (c • A).det = c ^ Nat.card ι * A.det := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq, mat_smul, Matrix.det_smul, Nat.card_eq_fintype_card, det_eq]

theorem det_diag [TrivialStar R] [Fintype ι] (d : ι → R) :
    (diag d).det = ∏ i, d i := by classical simp [det_eq]

theorem star_det [Finite ι] (A : Herm ι R) : star A.det = A.det := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq, ← Matrix.det_conjTranspose, conjTranspose_mat]

theorem det_push [Fintype ι] [DecidableEq ι] (A : Herm ι R) (M : Matrix ι ι R) :
    (A.push M).det = star M.det * M.det * A.det := by
  simp only [det_eq, mat_push, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [mul_comm _ (star _), mul_assoc]

theorem det_cast (T : Type*) [CommRing T] [StarRing T] [Algebra R T] [StarModule R T]
    [Finite ι] (A : Herm ι R) :
    (A.cast T).det = algebraMap R T A.det := by
  classical
  let := Fintype.ofFinite ι
  rw [det_eq, det_eq, RingHom.map_det]
  rfl

theorem isUnit_mat_iff [Fintype ι] [DecidableEq ι] (A : Herm ι R) :
    IsUnit A.mat ↔ IsUnit A.det := by rw [Matrix.isUnit_iff_isUnit_det, det_eq]

theorem mat_mul_inv [Fintype ι] [DecidableEq ι] {A : Herm ι R} (h : IsUnit A.det) :
    A.mat * A⁻¹.mat = 1 := by
  rw [mat_inv, Matrix.mul_nonsing_inv _ (A.det_eq ▸ h)]

theorem mat_inv_mul [Fintype ι] [DecidableEq ι] {A : Herm ι R} (h : IsUnit A.det) :
    A⁻¹.mat * A.mat = 1 := by
  rw [mat_inv, Matrix.nonsing_inv_mul _ (A.det_eq ▸ h)]

theorem inv_push [Fintype ι] [DecidableEq ι] (A : Herm ι R) (M : Matrix ι ι R) :
    (A.push M)⁻¹ = A⁻¹.push M⁻¹ᴴ := by
  apply mat_injective
  rw [mat_inv, mat_push, mat_push, mat_inv, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.conjTranspose_nonsing_inv, Matrix.mul_assoc]

variable [Finite ι]

protected theorem inv_inv {A : Herm ι R} (h : IsUnit A.det) : A⁻¹⁻¹ = A := by
  classical
  let := Fintype.ofFinite ι
  apply mat_injective
  rw [mat_inv, mat_inv, Matrix.nonsing_inv_nonsing_inv _ (A.det_eq ▸ h)]

theorem inv_of_not_isUnit {A : Herm ι R} (h : ¬IsUnit A.det) : A⁻¹ = 0 := by
  classical
  let := Fintype.ofFinite ι
  apply mat_injective
  rw [mat_inv, mat_zero, Matrix.nonsing_inv_apply_not_isUnit _ (A.det_eq ▸ h)]

protected theorem inv_one : (1 : Herm ι R)⁻¹ = 1 := by
  classical
  let := Fintype.ofFinite ι
  apply mat_injective
  simp

protected theorem inv_zero : (0 : Herm ι R)⁻¹ = 0 := by
  classical
  let := Fintype.ofFinite ι
  apply mat_injective
  simp

protected theorem inv_nonneg [PartialOrder R] {A : Herm ι R} (h : 0 ≤ A) : 0 ≤ A⁻¹ := by
  classical
  let := Fintype.ofFinite ι
  rw [nonneg_iff, mat_inv]
  exact (nonneg_iff.mp h).inv

end

section
variable [Field R] [StarRing R] [Finite ι]

theorem det_inv (A : Herm ι R) : A⁻¹.det = A.det⁻¹ := by
  classical
  let := Fintype.ofFinite ι
  simp [det_eq, Matrix.det_nonsing_inv]

theorem inv_diag [TrivialStar R] {d : ι → R} (h : ∀ i, d i ≠ 0) :
    (diag d)⁻¹ = diag (fun i => (d i)⁻¹) := by
  classical
  let := Fintype.ofFinite ι
  apply mat_injective
  rw [mat_inv, mat_diag, mat_diag]
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  simp [h]

protected theorem inv_smul [TrivialStar R] (c : R) (A : Herm ι R) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  classical
  let := Fintype.ofFinite ι
  obtain rfl | hc := eq_or_ne c 0
  · simp [Herm.inv_zero]
  apply mat_injective
  rw [mat_inv, mat_smul, mat_smul, mat_inv]
  rw [← Matrix.one_mul A.mat, ← Matrix.smul_mul, Matrix.mul_inv_rev]
  let := invertibleOfNonzero hc
  rw [Matrix.inv_smul 1 c (by simp), invOf_eq_inv]
  simp

theorem cast_inv (T : Type*) [Field T] [StarRing T] [Algebra R T] [StarModule R T]
    (A : Herm ι R) : A⁻¹.cast T = (A.cast T)⁻¹ := by
  classical
  let := Fintype.ofFinite ι
  by_cases h : IsUnit A.det
  · apply mat_injective
    rw [mat_inv]
    symm
    apply Matrix.inv_eq_right_inv
    change (algebraMap R T).mapMatrix A.mat * (algebraMap R T).mapMatrix A⁻¹.mat = 1
    rw [← map_mul, mat_mul_inv h, map_one]
  · rw [inv_of_not_isUnit h, cast_zero, inv_of_not_isUnit]
    rw [det_cast]
    simpa using h

theorem span_cast (T : Type*) [Field T] [StarRing T] [Algebra R T] [StarModule R T]
    (A : Herm ι R) (v : ι → R) :
    (A.cast T).span (algebraMap R T ∘ v) = algebraMap R T (A.span v) := by
  rw [span, span, ← cast_inv, quad_cast, map_inv₀]

theorem span_smul [TrivialStar R] (c : R) (A : Herm ι R) (v : ι → R) :
    (c • A).span v = c * A.span v := by
  simp [span, Herm.inv_smul, quad_smul, mul_comm]

variable [PartialOrder R]

theorem PD.isUnit_det {A : Herm ι R} (h : A.PD) : IsUnit A.det := by
  classical
  let := Fintype.ofFinite ι
  exact (A.isUnit_mat_iff).mp (pd_iff.mp h).isUnit

theorem PD.det_ne_zero {A : Herm ι R} (h : A.PD) : A.det ≠ 0 := h.isUnit_det.ne_zero

theorem pd_inv_iff {A : Herm ι R} : A⁻¹.PD ↔ A.PD := by
  classical
  let := Fintype.ofFinite ι
  rw [pd_iff, mat_inv, Matrix.posDef_inv_iff, pd_iff]

theorem PD.inv {A : Herm ι R} (h : A.PD) : A⁻¹.PD := pd_inv_iff.mpr h

theorem PD.inv_inv {A : Herm ι R} (h : A.PD) : A⁻¹⁻¹ = A := Herm.inv_inv h.isUnit_det

theorem delta_ne_zero_iff {A : Herm ι R} : A.delta ≠ 0 ↔ A.PD := by
  by_cases h : A.PD
  · rw [h.delta]
    exact iff_of_true h.det_ne_zero h
  · rw [delta_of_not h]
    exact iff_of_false (not_not_intro rfl) h

theorem delta_inv (A : Herm ι R) : A⁻¹.delta = A.delta⁻¹ := by
  by_cases h : A.PD
  · rw [h.inv.delta, h.delta, det_inv]
  · rw [delta_of_not (pd_inv_iff.not.mpr h), delta_of_not h, _root_.inv_zero]

variable [StarOrderedRing R]

theorem delta_one : (1 : Herm ι R).delta = 1 := pd_one.delta.trans det_one

theorem PD.span_pos {A : Herm ι R} (h : A.PD) {v : ι → R} (hv : v ≠ 0) : 0 < A.span v :=
  star_inv_pos (h.inv.quad_pos hv)

theorem delta_smul [TrivialStar R] {c : R} (hc : 0 ≤ c) (A : Herm ι R) :
    (c • A).delta = c ^ Nat.card ι * A.delta := by
  rcases hc.eq_or_lt with rfl | hc
  · cases isEmpty_or_nonempty ι
    · rw [Subsingleton.elim ((0 : R) • A) A]; simp
    · rw [zero_pow Nat.card_pos.ne', zero_mul, zero_smul]
      exact delta_of_not (fun h => h.ne_zero rfl)
  by_cases h : A.PD
  · rw [(h.smul hc).delta, h.delta, det_smul]
  · rw [delta_of_not ((pd_smul_iff hc).not.mpr h), delta_of_not h, mul_zero]

end

section
variable [Field R] [StarRing R] [Fintype ι] [DecidableEq ι]

theorem span_push (A : Herm ι R) (M : Matrix ι ι R) (v : ι → R) :
    (A.push M).span v = A.span (M⁻¹ *ᵥ v) := by
  rw [span, span, inv_push, quad_push, Matrix.conjTranspose_conjTranspose]

variable [PartialOrder R]

theorem PD.isUnit_mat {A : Herm ι R} (h : A.PD) : IsUnit A.mat :=
  (pd_iff.mp h).isUnit

theorem delta_push (A : Herm ι R) (M : Matrix ι ι R) :
    (A.push M).delta = star M.det * M.det * A.delta := by
  by_cases hm : IsUnit M
  · by_cases h : A.PD
    · rw [h.delta, ((pd_push_iff hm).mpr h).delta, det_push]
    · rw [delta_of_not ((pd_push_iff hm).not.mpr h), delta_of_not h, mul_zero]

  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hm
    rw [hm, mul_zero, zero_mul]
    exact delta_of_not fun h => h.det_ne_zero (by rw [det_push, hm, mul_zero, zero_mul])

end

section
variable [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
variable [Field S] [StarRing S] [PartialOrder S] [StarOrderedRing S]
  [TrivialStar S] [Algebra S R]

variable (S R) in
theorem algebraMap_strictMono_of_trivial [TrivialStar R] [Nontrivial R] :
    StrictMono (algebraMap S R) := by
  let : StarModule S R := ⟨by intros; simp⟩
  exact Herm.algebraMap_strictMono S R

instance [StarModule S R] [NoZeroDivisors R] [CharZero R] :
    IsStrictOrderedModule S (Herm ι R) where
  smul_lt_smul_of_pos_left _ h _ _ k :=
    lt_of_le_of_ne (smul_le_smul_of_nonneg_left k.le h.le)
      ((smul_right_injective _ h.ne').ne k.ne)
  smul_lt_smul_of_pos_right _ h _ _ k :=
    lt_of_le_of_ne (smul_le_smul_of_nonneg_right k.le h.le)
      ((smul_left_injective _ h.ne').ne k.ne)

end
end OAI.NumberTheory.BSD.Herm

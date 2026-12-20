module
public import OAI.NumberTheory.BSD.RADCOM.HMat.Det
public import OAI.NumberTheory.BSD.RADCOM.QMat.Complex
import OAI.NumberTheory.BSD.RADCOM.QMat.Entries
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

/-!
# Comparing quaternionic and complex determinants

`QMat.complexDet` is the determinant after complex projection. We use
this when the matrix actually has complex entries, and identify its
norm with `QMat.gdet` then. For a Hermitian matrix `W`, take the real part
(no information lost) and write `W.complexDet`; this gives a **signed**
determinant useful for the Euler formula of width lines.
-/

@[expose] public noncomputable section

open scoped Quaternion Matrix

namespace OAI.NumberTheory.BSD.RADCOM

variable {ι : Type}

namespace QMat

section Definition

/-- Determinant of the complex projection. -/
def complexDet [Finite ι] (A : QMat ι ι) : ℂ :=
  @Matrix.det ι (Classical.typeDecidableEq ι) (Fintype.ofFinite ι) _ _ A.complex

theorem complexDet_eq [f : Fintype ι] [d : DecidableEq ι] (A : QMat ι ι) :
    A.complexDet = A.complex.det :=
  congrArg₂ (fun d f => @Matrix.det ι d f _ _ A.complex)
    (Subsingleton.elim (Classical.typeDecidableEq ι) d)
    (Subsingleton.elim (Fintype.ofFinite ι) f)

variable [Finite ι]

@[simp] theorem complexDet_one : (1 : QMat ι ι).complexDet = 1 := by
  classical
  let := Fintype.ofFinite ι
  simp [complexDet_eq]

theorem complexDet_adj (A : QMat ι ι) : A.adj.complexDet = star A.complexDet := by
  classical
  let := Fintype.ofFinite ι
  rw [complexDet_eq, complexDet_eq, complex_adj, Matrix.det_conjTranspose]

theorem complexDet_mul_of_left {A : QMat ι ι} (h : A.EntriesIn qComplex)
    (B : QMat ι ι) :
    (A * B).complexDet = A.complexDet * B.complexDet := by
  classical
  let := Fintype.ofFinite ι
  rw [complexDet_eq, complexDet_eq, complexDet_eq, complex_mul_of_left h, Matrix.det_mul]

theorem complexDet_mul_of_right (A : QMat ι ι) {B : QMat ι ι}
    (h : B.EntriesIn qComplex) :
    (A * B).complexDet = A.complexDet * B.complexDet := by
  classical
  let := Fintype.ofFinite ι
  rw [complexDet_eq, complexDet_eq, complexDet_eq, complex_mul_of_right _ h, Matrix.det_mul]

end Definition

section Bridge

variable [Fintype ι]

private def halves : QCol ι ≃ₗ[ℝ] (ι → ℂ) × (ι → ℂ) where
  toFun x := ⟨fun i => complexProj (x i ()), fun i => complexProj (x i () * (-qj))⟩
  invFun y := ofMatrix (Matrix.of fun i _ => (y.1 i : ℍ) + (y.2 i : ℍ) * qj)
  map_add' x y := by
    apply Prod.ext <;> funext i <;> simp [_root_.add_mul]
    exact add_comm _ _
  map_smul' r x := by
    apply Prod.ext <;> funext i <;> simp
  left_inv x := by
    refine ext fun i _ => ?_
    rw [ofMatrix_apply, Matrix.of_apply]
    ext <;> simp
  right_inv y := by
    apply Prod.ext <;> funext i <;> apply Complex.ext <;> simp [ofMatrix_apply]

private theorem halves_mul [DecidableEq ι] {A : QMat ι ι} (h : A.EntriesIn qComplex)
    (x : QCol ι) :
    halves (A * x) =
      LinearMap.prodMap (A.complex.toLin'.restrictScalars ℝ)
        (A.complex.toLin'.restrictScalars ℝ) (halves x) := by
  change _ = (A.complex.toLin' (halves x).1, A.complex.toLin' (halves x).2)
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
  apply Prod.ext <;> funext i
  · change complexProj ((A * x) i ()) = ∑ j, A.complex i j * complexProj (x j ())
    rw [mul_apply_fintype, map_sum]
    exact Finset.sum_congr rfl fun j _ => complexProj_mul_of_left (h i j) _
  · change complexProj ((A * x) i () * (-qj)) =
      ∑ j, A.complex i j * complexProj (x j () * (-qj))
    rw [mul_apply_fintype, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.mul_assoc]
    exact complexProj_mul_of_left (h i j) _

private theorem det_colMap_complex [DecidableEq ι] {A : QMat ι ι}
    (h : A.EntriesIn qComplex) :
    LinearMap.det A.colMap = (‖A.complex.det‖ ^ 2) ^ 2 := by
  let f := A.complex.toLin'.restrictScalars ℝ
  have hsplit :
      halves.toLinearMap.comp (A.colMap.comp halves.symm.toLinearMap) =
        LinearMap.prodMap f f := by
    apply LinearMap.ext
    intro y
    change halves (A * halves.symm y) = _
    rw [halves_mul h, LinearEquiv.apply_symm_apply]
  have hf : LinearMap.det f = ‖A.complex.det‖ ^ 2 := by
    unfold f
    rw [LinearMap.det_restrictScalars,
      LinearMap.det_toLin', Algebra.norm_complex_eq]
    exact Complex.normSq_eq_norm_sq _
  rw [← LinearMap.det_conj _ halves, hsplit, LinearMap.det_prodMap, hf, ← pow_two]

end Bridge

theorem gdet_complex [Finite ι] {A : QMat ι ι} (h : A.EntriesIn qComplex) :
    A.gdet = ‖A.complexDet‖ := by
  classical
  let := Fintype.ofFinite ι
  rw [gdet, complexDet_eq, det_colMap_complex h, abs_of_nonneg (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem vol_complex [Finite ι] {A : QMat ι ι} (h : A.EntriesIn qComplex) :
    A.vol = ‖A.complexDet‖ ^ 2 := by
  rw [vol, HMat.det, HMat.mat_sq, gdet_complex (h.adj.mul h),
    complexDet_mul_of_right _ h, complexDet_adj, norm_mul, norm_star, pow_two]

section Cast

variable [Fintype ι] [DecidableEq ι]

theorem complexDet_ofComplex (A : Matrix ι ι ℂ) :
    (ofComplex A).complexDet = A.det := by
  rw [complexDet_eq, complex_ofComplex]

theorem gdet_ofComplex (A : Matrix ι ι ℂ) :
    (ofComplex A).gdet = ‖A.det‖ := by
  rw [gdet_complex (entriesIn_ofComplex _), complexDet_ofComplex]

theorem vol_ofComplex (A : Matrix ι ι ℂ) :
    (ofComplex A).vol = ‖A.det‖ ^ 2 := by
  rw [vol_complex (entriesIn_ofComplex _), complexDet_ofComplex]

private theorem det_map_real (A : Matrix ι ι ℝ) :
    (A.map fun x => (x : ℂ)).det = (A.det : ℂ) :=
  (RingHom.map_det Complex.ofRealHom A).symm

theorem complexDet_ofReal (A : Matrix ι ι ℝ) :
    (ofReal A).complexDet = (A.det : ℂ) := by
  rw [← ofComplex_map_real, complexDet_ofComplex, det_map_real]

theorem gdet_ofReal (A : Matrix ι ι ℝ) :
    (ofReal A).gdet = |A.det| := by
  rw [← ofComplex_map_real, gdet_ofComplex, det_map_real, Complex.norm_real, Real.norm_eq_abs]

theorem vol_ofReal (A : Matrix ι ι ℝ) :
    (ofReal A).vol = A.det ^ 2 := by
  rw [← ofComplex_map_real, vol_ofComplex, det_map_real, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]

private theorem det_map_int (A : Matrix ι ι ℤ) :
    (A.map fun x => (x : ℝ)).det = (A.det : ℝ) :=
  (RingHom.map_det (Int.castRingHom ℝ) A).symm

theorem complexDet_ofInt (A : Matrix ι ι ℤ) :
    (ofInt A).complexDet = (A.det : ℂ) := by
  rw [← ofReal_map_int, complexDet_ofReal, det_map_int, Complex.ofReal_intCast]

theorem gdet_ofInt (A : Matrix ι ι ℤ) :
    (ofInt A).gdet = |(A.det : ℝ)| := by
  rw [← ofReal_map_int, gdet_ofReal, det_map_int]

theorem vol_ofInt (A : Matrix ι ι ℤ) :
    (ofInt A).vol = (A.det : ℝ) ^ 2 := by
  rw [← ofReal_map_int, vol_ofReal, det_map_int]

private theorem det_map_rat (A : Matrix ι ι ℚ) :
    (A.map fun x => (x : ℝ)).det = (A.det : ℝ) :=
  (RingHom.map_det (Rat.castHom ℝ) A).symm

theorem complexDet_ofRat (A : Matrix ι ι ℚ) :
    (ofRat A).complexDet = (A.det : ℂ) := by
  rw [← ofReal_map_rat, complexDet_ofReal, det_map_rat, Complex.ofReal_ratCast]

theorem gdet_ofRat (A : Matrix ι ι ℚ) :
    (ofRat A).gdet = |(A.det : ℝ)| := by
  rw [← ofReal_map_rat, gdet_ofReal, det_map_rat]

theorem vol_ofRat (A : Matrix ι ι ℚ) :
    (ofRat A).vol = (A.det : ℝ) ^ 2 := by
  rw [← ofReal_map_rat, vol_ofReal, det_map_rat]

end Cast

end QMat

namespace HMat

section

variable [Finite ι]

/-- Signed determinant of the complex projection of a Hermitian matrix. -/
def complexDet (W : HMat ι) : ℝ := W.mat.complexDet.re

theorem coe_complexDet (W : HMat ι) :
    (W.complexDet : ℂ) = W.mat.complexDet := by
  apply Complex.conj_eq_iff_re.mp
  change star W.mat.complexDet = _
  rw [← QMat.complexDet_adj, W.adj_mat]

end

theorem complexDet_eq [Fintype ι] [DecidableEq ι] (W : HMat ι) :
    (W.complexDet : ℂ) = W.mat.complex.det := by
  rw [coe_complexDet, QMat.complexDet_eq]

variable [Finite ι]

theorem det_eq_abs_complexDet {W : HMat ι} (h : W.EntriesIn qComplex) :
    W.det = |W.complexDet| := by
  rw [det, QMat.gdet_complex h, ← coe_complexDet, Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem complexDet_one : (1 : HMat ι).complexDet = 1 := by
  simp [complexDet]

theorem complexDet_pull (W : HMat ι) {B : QMat ι ι} (h : B.EntriesIn qComplex) :
    (W.pull B).complexDet = W.complexDet * B.vol := by
  apply Complex.ofReal_injective
  rw [coe_complexDet, mat_pull, QMat.complexDet_mul_of_right _ h,
    QMat.complexDet_mul_of_left h.adj, QMat.complexDet_adj, QMat.vol_complex h,
    Complex.ofReal_mul, coe_complexDet, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_conj_mul_self]
  rw [mul_comm _ W.mat.complexDet, mul_assoc]
  rfl

end HMat

end OAI.NumberTheory.BSD.RADCOM

module
public import OAI.NumberTheory.BSD.RADCOM.C05.EI.SymMat
public import OAI.NumberTheory.BSD.RADCOM.QMat.Split
public import OAI.NumberTheory.BSD.RADCOM.HMat.Analysis

/-!
# Real and Hermitian matrices

Bridge between `SymMat` (real symmetric) and `HMat` (quaternionic Hermitian)
for finite indices.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM
open Energy
open scoped Quaternion RealInnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def Energy.SymMat.toHMat : SymMat ι →L[ℝ] HMat ι :=
  LinearMap.toContinuousLinearMap {
    toFun A := ⟨QMat.ofReal A.mat, by simp⟩
    map_add' _ _ := HMat.ext (by simp)
    map_smul' _ _ := HMat.ext (by simp)
  }

namespace HMat

@[simp] theorem mat_toHMat (A : SymMat ι) :
    (SymMat.toHMat A).mat = QMat.ofReal A.mat := rfl

def real : HMat ι →L[ℝ] SymMat ι :=
  LinearMap.toContinuousLinearMap {
    toFun A := ⟨Matrix.of fun i j => (A i j).re, by
      ext i j
      simp [← A.star_apply i j]⟩
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp
  }

@[simp] theorem real_apply (A : HMat ι) (i j : ι) :
    (real A).mat i j = (A i j).re := rfl

@[simp] theorem real_toHMat (A : SymMat ι) : real (SymMat.toHMat A) = A := by ext; simp

theorem toHMat_real (A : HMat ι) : SymMat.toHMat (real A) = A.rePart := ext_apply fun _ _ => rfl

theorem inner_toHMat (A : HMat ι) (B : SymMat ι) :
    ⟪A, SymMat.toHMat B⟫ = (real A).dot B := by
  rw [inner_eq_tr, SymMat.dot_eq, QMat.tr_fintype, Matrix.trace]
  simp only [QMat.mul_apply_fintype, mat_toHMat, QMat.ofReal_apply,
    Quaternion.mul_coe_eq_smul, QMat.re_sum, Quaternion.re_smul,
    Matrix.diag_apply, Matrix.mul_apply, real_apply, smul_eq_mul, mul_comm]

theorem tr_real (A : HMat ι) : (real A).mat.trace = A.tr := by
  rw [Matrix.trace, tr, QMat.tr_fintype]; rfl

end HMat

namespace Energy.SymMat

theorem toHMat_injective : Function.Injective (toHMat (ι := ι)) :=
  Function.LeftInverse.injective HMat.real_toHMat

@[simp] theorem toHMat_inj {A B : SymMat ι} : toHMat A = toHMat B ↔ A = B :=
  toHMat_injective.eq_iff

@[simp] theorem toHMat_eq_zero {A : SymMat ι} : toHMat A = 0 ↔ A = 0 := by
  rw [← map_zero toHMat, toHMat_inj]

@[simp] theorem toHMat_one [DecidableEq ι] : toHMat (1 : SymMat ι) = 1 :=
  HMat.ext (by simp)

theorem tr_toHMat (A : SymMat ι) : (toHMat A).tr = A.mat.trace := by
  rw [← HMat.tr_real, HMat.real_toHMat]

theorem toHMat_dot (A B : SymMat ι) : ⟪toHMat A, toHMat B⟫ = A.dot B := by
  rw [HMat.inner_toHMat, HMat.real_toHMat]

theorem toHMat_pull (M : Matrix ι κ ℝ) (A : SymMat ι) :
    toHMat (pull M A) = (toHMat A).pull (QMat.ofReal M) :=
  HMat.ext (by simp [mat_pull, QMat.ofReal_mul])

theorem toHMat_sq (x : ι → ℝ) : toHMat (sq x) = (QMat.realCol x).cov := by
  refine HMat.ext (QMat.ext fun i j => ?_)
  simp [mat_sq, Matrix.vecMulVec_apply, QMat.mul_apply_fintype]

end Energy.SymMat

namespace HMat

@[simp] theorem real_one [DecidableEq ι] : real (1 : HMat ι) = 1 := by
  rw [← SymMat.toHMat_one, real_toHMat]

theorem ev_real_self (A : HMat ι) (x : ι → ℝ) :
    (real A).ev x x = A.quad (QMat.realCol x) := by
  rw [← SymMat.dot_sq, ← inner_toHMat, SymMat.toHMat_sq,
    inner_eq_tr, mat_cov, ← QMat.mul_assoc, QMat.tr_mul_comm, quad, QMat.mul_assoc]

theorem real_pull (M : Matrix ι κ ℝ) (A : HMat ι) :
    real (A.pull (QMat.ofReal M)) = SymMat.pull M (real A) := by
  refine SymMat.ext_ev fun x => ?_
  rw [SymMat.ev_pull, ev_real_self, ev_real_self, ← QMat.ofReal_vec, QMat.vec_def]
  simp only [quad, mat_pull, QMat.adj_mul, QMat.mul_assoc]

theorem monotone_real : Monotone (real (ι := ι)) := by
  intro A B h
  refine SymMat.le_iff.mpr fun x => ?_
  rw [ev_real_self, ev_real_self]
  exact quad_le h _

theorem real_nonneg {A : HMat ι} (h : 0 ≤ A) : 0 ≤ real A := by
  simpa using monotone_real h

end HMat

namespace QMat

theorem realCol_injective : Function.Injective (realCol (ι := ι)) := by
  intro x y h
  funext i
  exact congrArg (fun z : QCol ι => (z i ()).re) h

theorem realCol_eq_zero {x : ι → ℝ} : realCol x = 0 ↔ x = 0 := by
  rw [← map_zero realCol, realCol_injective.eq_iff]

theorem coord_ofReal_mul (M : Matrix ι κ ℝ) (x : QCol κ) (i : ι) (r : Fin 4) :
    coord (ofReal M * x) (i, r) = M.mulVec (fun j => coord x (j, r)) i := by
  simp only [coord_apply, mul_apply_fintype, ofReal_apply, Quaternion.coe_mul_eq_smul,
    inner_sum, real_inner_smul_right, Matrix.mulVec, dotProduct]

end QMat

theorem HMat.PosDef.real {A : HMat ι} (h : A.PosDef) : (HMat.real A).PD := by
  intro x hx
  rw [HMat.ev_real_self]
  exact h (QMat.realCol_eq_zero.not.mpr hx)

namespace Energy.SymMat

theorem toHMat_quad (A : SymMat ι) (x : QCol ι) :
    (toHMat A).quad x = ∑ r : Fin 4,
      A.ev (fun i => QMat.coord x (i, r)) (fun i => QMat.coord x (i, r)) := by
  rw [HMat.quad_eq_inner, HMat.mat_toHMat]
  conv_lhs => arg 2; rw [← QMat.split_vec_coord x]
  rw [QMat.split_vec_inner, dotProduct, Fintype.sum_prod_type_right]
  simp only [QMat.coord_ofReal_mul, ev_eq, dotProduct]

theorem monotone_toHMat : Monotone (toHMat (ι := ι)) := by
  intro A B h
  refine HMat.le_iff.mpr fun x => ?_
  rw [toHMat_quad, toHMat_quad]
  exact Finset.sum_le_sum fun _ _ => le_iff.mp h _

@[simp] theorem toHMat_le {A B : SymMat ι} : toHMat A ≤ toHMat B ↔ A ≤ B :=
  ⟨fun h => by simpa using HMat.monotone_real h, fun h => monotone_toHMat h⟩

@[simp] theorem toHMat_nonneg {A : SymMat ι} : 0 ≤ toHMat A ↔ 0 ≤ A := by
  rw [← map_zero toHMat, toHMat_le]

theorem PD.toHMat {A : SymMat ι} (h : A.PD) : (toHMat A).PosDef := by
  intro x hx
  rw [toHMat_quad]
  apply Finset.sum_pos'
  · exact fun _ _ => nonneg_iff.mp h.nonneg _
  have h' : ∃ r : Fin 4, (fun i => QMat.coord x (i,r)) ≠ 0 := by
    by_contra! hn
    apply hx
    have hz : QMat.coord x = 0 :=
      funext fun ⟨i, r⟩ => congrFun (hn r) i
    rw [← QMat.split_vec_coord x, hz, map_zero]
  exact h'.imp fun r hr => ⟨Finset.mem_univ _, h _ hr⟩

@[simp] theorem toHMat_posDef {A : SymMat ι} : (toHMat A).PosDef ↔ A.PD :=
  ⟨fun h => by simpa using h.real, fun h => h.toHMat⟩

end Energy.SymMat
end OAI.NumberTheory.BSD.RADCOM

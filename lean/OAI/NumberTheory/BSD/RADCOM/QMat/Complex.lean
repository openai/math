module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Cast

/-!
# Real and complex projection of quaternionic matrices

For arbitrary axes. The projected matrix of course still has finite
support, but is packaged as a plain mathlib matrix. Each projection
respects matrix multiplication when either factor is over the target
coefficient field.
-/

@[expose] public noncomputable section

open scoped Quaternion

namespace OAI.NumberTheory.BSD.RADCOM.QMat

variable {ι κ γ δ : Type}

open scoped Matrix

/-- Complex projection linear map. -/
def complexProj : ℍ →ₗ[ℝ] ℂ where
  toFun q := ⟨q.re, q.imI⟩
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

@[simp] theorem complexProj_re (q : ℍ) : (complexProj q).re = q.re := rfl

@[simp] theorem complexProj_im (q : ℍ) : (complexProj q).im = q.imI := rfl

@[simp] theorem complexProj_coe (z : ℂ) : complexProj (z : ℍ) = z := rfl

@[simp] theorem complexProj_zero : complexProj 0 = 0 := rfl

@[simp] theorem complexProj_one : complexProj 1 = 1 := rfl

@[simp] theorem complexProj_star (q : ℍ) :
    complexProj (star q) = star (complexProj q) := by
  apply Complex.ext <;> simp

theorem complexProj_mul_of_left {p : ℍ} (hp : p ∈ qComplex) (q : ℍ) :
    complexProj (p * q) = complexProj p * complexProj q := by
  obtain ⟨z,rfl⟩ := mem_qComplex.mp hp
  apply Complex.ext <;> simp

theorem complexProj_mul_of_right (p : ℍ) {q : ℍ} (hq : q ∈ qComplex) :
    complexProj (p * q) = complexProj p * complexProj q := by
  obtain ⟨z,rfl⟩ := mem_qComplex.mp hq
  apply Complex.ext <;> simp

/-- Real projection of matrix entries. -/
def real (A : QMat ι κ) : Matrix ι κ ℝ := Matrix.of fun i j => (A i j).re

/-- Complex (1,i)-projection of matrix entries. -/
def complex (A : QMat ι κ) : Matrix ι κ ℂ := Matrix.of fun i j => complexProj (A i j)

@[simp] theorem real_apply (A : QMat ι κ) (i j) :
    A.real i j = (A i j).re := rfl

@[simp] theorem complex_apply (A : QMat ι κ) (i j) :
    A.complex i j = complexProj (A i j) := rfl

@[simp] theorem real_zero : (0 : QMat ι κ).real = 0 := rfl

@[simp] theorem real_one [Finite ι] [DecidableEq ι] : (1 : QMat ι ι).real = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [real_apply, one_apply, Matrix.one_apply]
  split <;> rfl

@[simp] theorem real_add (A B : QMat ι κ) :
    (A+B).real = A.real + B.real := rfl

@[simp] theorem real_neg (A : QMat ι κ) : (-A).real = -A.real := rfl

@[simp] theorem real_sub (A B : QMat ι κ) :
    (A-B).real = A.real - B.real := by
  simp only [sub_eq_add_neg, real_add, real_neg]

@[simp] theorem real_smul (r : ℝ) (A : QMat ι κ) :
    (r • A).real = r • A.real := rfl

@[simp] theorem real_adj (A : QMat ι κ) : A.adj.real = A.realᵀ :=
  Matrix.ext fun _ _ => by simp

section

variable [Finite ι] [Finite κ]

@[simp] theorem real_ofReal (A : Matrix ι κ ℝ) : (ofReal A).real = A := rfl

@[simp] theorem ofReal_real_eq_self {A : QMat ι κ} :
    ofReal A.real = A ↔ A.EntriesIn qReal := by
  rw [← exists_ofReal_iff]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨M,rfl⟩
  rw [real_ofReal]

theorem EntriesIn.ofReal_real {A : QMat ι κ} (h : A.EntriesIn qReal) :
    ofReal A.real = A :=
  ofReal_real_eq_self.mpr h

end

@[simp] theorem complex_zero : (0 : QMat ι κ).complex = 0 := rfl

@[simp] theorem complex_one [Finite ι] [DecidableEq ι] : (1 : QMat ι ι).complex = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [complex_apply, one_apply, Matrix.one_apply]
  split <;> rfl

@[simp] theorem complex_add (A B : QMat ι κ) :
    (A+B).complex = A.complex + B.complex := rfl

@[simp] theorem complex_neg (A : QMat ι κ) : (-A).complex = -A.complex := rfl

@[simp] theorem complex_sub (A B : QMat ι κ) :
    (A-B).complex = A.complex - B.complex := by
  simp only [sub_eq_add_neg, complex_add, complex_neg]

@[simp] theorem complex_smul (r : ℝ) (A : QMat ι κ) :
    (r • A).complex = r • A.complex :=
  Matrix.ext fun i j => map_smul complexProj r (A i j)

@[simp] theorem complex_adj (A : QMat ι κ) : A.adj.complex = A.complexᴴ :=
  Matrix.ext fun _ _ => complexProj_star _

section

variable [Finite ι] [Finite κ]

@[simp] theorem complex_ofComplex (A : Matrix ι κ ℂ) : (ofComplex A).complex = A := rfl

@[simp] theorem ofComplex_complex_eq_self {A : QMat ι κ} :
    ofComplex A.complex = A ↔ A.EntriesIn qComplex := by
  rw [← exists_ofComplex_iff]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨M,rfl⟩
  rw [complex_ofComplex]

theorem EntriesIn.ofComplex_complex {A : QMat ι κ} (h : A.EntriesIn qComplex) :
    ofComplex A.complex = A :=
  ofComplex_complex_eq_self.mpr h

end

@[simp] theorem complex_ofReal [Finite ι] [Finite κ] (A : Matrix ι κ ℝ) :
    (ofReal A).complex = A.map (↑) := rfl

theorem complex_of_real {A : QMat ι κ} (h : A.EntriesIn qReal) :
    A.complex = A.real.map (↑) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨x,hx⟩ := mem_qReal.mp (h i j)
  rw [complex_apply, Matrix.map_apply, real_apply, ← hx]
  rfl

section Mul

variable [Fintype κ] {A : QMat ι κ} {B : QMat κ γ}

theorem complex_mul_of_left (h : A.EntriesIn qComplex) (B : QMat κ γ) :
    (A * B).complex = A.complex * B.complex := by
  refine Matrix.ext fun i j => ?_
  rw [complex_apply, mul_apply_fintype, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => complexProj_mul_of_left (h i k) _

theorem complex_mul_of_right (A : QMat ι κ) (h : B.EntriesIn qComplex) :
    (A * B).complex = A.complex * B.complex := by
  refine Matrix.ext fun i j => ?_
  rw [complex_apply, mul_apply_fintype, map_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => complexProj_mul_of_right _ (h k j)

theorem real_mul_of_left (h : A.EntriesIn qReal) (B : QMat κ γ) :
    (A * B).real = A.real * B.real := by
  refine Matrix.ext fun i j => ?_
  rw [real_apply, mul_apply_fintype, re_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨x,hx⟩ := mem_qReal.mp (h i k)
  simp [← hx]

theorem real_mul_of_right (A : QMat ι κ) (h : B.EntriesIn qReal) :
    (A * B).real = A.real * B.real := by
  refine Matrix.ext fun i j => ?_
  rw [real_apply, mul_apply_fintype, re_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨x,hx⟩ := mem_qReal.mp (h k j)
  simp [← hx]

end Mul

end OAI.NumberTheory.BSD.RADCOM.QMat

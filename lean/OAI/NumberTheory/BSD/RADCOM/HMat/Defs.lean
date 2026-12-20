module
public import OAI.NumberTheory.BSD.RADCOM.QMat.Algebra

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open scoped Quaternion

/-- Quaternionic Hermitian matrices of finite support. -/
structure HMat (ι : Type) where
  mat : QMat ι ι
  adj_mat : mat.adj = mat

variable {ι κ : Type}

/-- Entrywise projection onto the real line. -/
def QMat.rePart (M : QMat ι κ) : QMat ι κ :=
  M.map (fun q => (q.re : ℍ)) (by simp)

@[simp] theorem QMat.rePart_apply (M : QMat ι κ) (i j) :
    M.rePart i j = (M i j).re := rfl

namespace HMat

attribute [simp] adj_mat

instance : CoeFun (HMat ι) (fun _ => ι → ι → ℍ) := ⟨fun A => A.mat⟩

theorem mat_injective : Function.Injective (mat : HMat ι → QMat ι ι) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

@[simp] theorem mat_inj {A B : HMat ι} : A.mat = B.mat ↔ A = B := mat_injective.eq_iff

@[ext] theorem ext {A B : HMat ι} (h : A.mat = B.mat) : A = B := mat_injective h

theorem ext_apply {A B : HMat ι} (h : ∀ i j, A i j = B i j) : A = B :=
  ext (QMat.ext h)

theorem star_apply (A : HMat ι) (i j) : star (A i j) = A j i :=
  congrArg (fun M : QMat _ _ => M j i) A.adj_mat

/-- Diagonal entry (real). -/
def diagonal (A : HMat ι) (i : ι) : ℝ := (A i i).re

@[simp] theorem coe_diagonal (A : HMat ι) (i) : (A.diagonal i : ℍ) = A i i :=
  (Quaternion.star_eq_self.mp (A.star_apply i i)).symm

/-- Supported on the given axes. -/
def On (A : HMat ι) (s : Finset ι) : Prop := A.mat.On s

/-- All entries belong to a given set. -/
def EntriesIn (A : HMat ι) {S : Type} [SetLike S ℍ] (s : S) : Prop :=
  A.mat.EntriesIn s

/-- Entrywise real part. -/
def rePart (A : HMat ι) : HMat ι := ⟨A.mat.rePart, by
  apply QMat.ext
  intro i j
  simp only [QMat.adj_apply, QMat.rePart_apply]
  rw [Quaternion.star_coe, ← A.star_apply j i]
  simp⟩

@[simp] theorem mat_rePart (A : HMat ι) : A.rePart.mat = A.mat.rePart := rfl

section Module

instance : Zero (HMat ι) := ⟨⟨0, QMat.adj_zero⟩⟩

instance : Add (HMat ι) := ⟨fun A B => ⟨A.mat + B.mat, by simp⟩⟩

instance : Neg (HMat ι) := ⟨fun A => ⟨-A.mat, by simp⟩⟩

instance : Sub (HMat ι) := ⟨fun A B => ⟨A.mat - B.mat, by simp⟩⟩

@[simp] theorem mat_zero : (0 : HMat ι).mat = 0 := rfl

@[simp] theorem mat_add (A B : HMat ι) : (A+B).mat = A.mat + B.mat := rfl

@[simp] theorem mat_neg (A : HMat ι) : (-A).mat = -A.mat := rfl

@[simp] theorem mat_sub (A B : HMat ι) : (A-B).mat = A.mat - B.mat := rfl

instance : SMul ℕ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.nsmul_apply, QMat.nsmul_apply, star_smul, star_apply]
    rfl⟩⟩

@[simp] theorem mat_nat_smul (x : ℕ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℤ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.zsmul_apply, QMat.zsmul_apply, star_smul, star_apply]
    rfl⟩⟩

@[simp] theorem mat_int_smul (x : ℤ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℚ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by apply QMat.ext; simp [star_apply]⟩⟩

@[simp] theorem mat_rat_smul (x : ℚ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : SMul ℝ (HMat ι) :=
  ⟨fun x A => ⟨x • A.mat, by simp⟩⟩

@[simp] theorem mat_smul (x : ℝ) (A : HMat ι) : (x • A).mat = x • A.mat := rfl

instance : AddCommGroup (HMat ι) :=
  mat_injective.addCommGroup mat mat_zero mat_add mat_neg mat_sub
    (fun _ _ => mat_nat_smul ..) (fun _ _ => mat_int_smul ..)

def matAddHom : HMat ι →+ QMat ι ι := ⟨⟨mat, mat_zero⟩, mat_add⟩

instance : Module ℚ (HMat ι) :=
  Function.Injective.module ℚ matAddHom mat_injective mat_rat_smul

instance : Module ℝ (HMat ι) :=
  Function.Injective.module ℝ matAddHom mat_injective mat_smul

def matLinear : HMat ι →ₗ[ℝ] QMat ι ι where
  toFun := mat
  map_add' := mat_add
  map_smul' := mat_smul

@[simp] theorem matLinear_apply (A : HMat ι) : matLinear A = A.mat := rfl

@[simp] theorem mat_sum {γ : Type*} (s : Finset γ) (f : γ → HMat ι) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat :=
  map_sum matAddHom _ _

end Module

section Diagonal

instance [Finite ι] : One (HMat ι) := ⟨⟨1, QMat.adj_one⟩⟩

@[simp] theorem mat_one [Finite ι] : (1 : HMat ι).mat = 1 := rfl

/-- Identity on a finite set of axes. -/
def diagId (s : Finset ι) : HMat ι := ⟨QMat.diagId s, by
  classical
  apply QMat.ext; intro i j
  rw [QMat.adj_apply, QMat.diagId_apply, QMat.diagId_apply]
  by_cases h : i = j
  · subst j; split <;> simp
  simp [h, Ne.symm h]⟩

@[simp] theorem mat_diagId (s : Finset ι) : (diagId s).mat = QMat.diagId s := rfl

/-- Real number as a one-by-one Hermitian matrix. -/
def scalar (x : ℝ) : HMat Unit := ⟨QMat.scalar x, by apply QMat.ext; simp⟩

@[simp] theorem mat_scalar (x : ℝ) : (scalar x).mat = QMat.scalar x := rfl

end Diagonal
end HMat

open scoped Classical in
/-- Diagonal matrix. -/
def QMat.diag [Finite ι] (d : ι → ℍ) : QMat ι ι :=
  .ofMatrix (Matrix.of (fun i j => if i = j then d i else 0))

theorem QMat.diag_apply [Finite ι] [DecidableEq ι] (d : ι → ℍ) (i j) :
    diag d i j = if i = j then d i else 0 := by
  unfold diag; rw [ofMatrix_apply, Matrix.of_apply]; split <;> rfl

namespace HMat

/-- Diagonal matrix. -/
def diag [Finite ι] (d : ι → ℝ) : HMat ι :=
  ⟨QMat.diag (fun i => d i), by
    classical
    apply QMat.ext; intro i j
    rw [QMat.adj_apply, QMat.diag_apply, QMat.diag_apply]
    by_cases h : i = j
    · subst j; simp
    simp [h, Ne.symm h]⟩

@[simp] theorem mat_diag [Finite ι] (d : ι → ℝ) :
    (diag d).mat = QMat.diag (fun i => d i) := rfl

/-- Pull back the form along `M`. -/
def pull (A : HMat ι) (M : QMat ι κ) : HMat κ :=
  ⟨M.adj * A.mat * M, by simp [QMat.mul_assoc]⟩

@[simp] theorem mat_pull (A : HMat ι) (M : QMat ι κ) :
    (A.pull M).mat = M.adj * A.mat * M := rfl

/-- Transform by congruence (pullback along the adjoint). -/
def push (A : HMat ι) (M : QMat κ ι) : HMat κ :=
  ⟨M * A.mat * M.adj, by simp [QMat.mul_assoc]⟩

@[simp] theorem mat_push (A : HMat ι) (M : QMat κ ι) :
    (A.push M).mat = M * A.mat * M.adj := rfl

/-- Select principal submatrix (may repeat indices). -/
def select (A : HMat ι) [Finite κ] (f : κ → ι) : HMat κ :=
  A.push (QMat.select f)

@[simp] theorem mat_select (A : HMat ι) [Finite κ] (f : κ → ι) :
    (A.select f).mat = QMat.select f * A.mat * (QMat.select f).adj := rfl

/-- Restrict to a finite set of axes (result indexed by subtype). -/
def restr (A : HMat ι) (s : Finset ι) : HMat s := A.select Subtype.val

end HMat

/-- Hermitian part. -/
def QMat.herm (M : QMat ι ι) : HMat ι :=
  ⟨(2:ℝ)⁻¹ • (M + M.adj), by simp [add_comm]⟩

@[simp] theorem HMat.mat_herm (M : QMat ι ι) :
    M.herm.mat = (2:ℝ)⁻¹ • (M + M.adj) := rfl

/-- Gram form of the columns (`M^*M`; rank-at-most-one for a row vector). -/
def QMat.sq (M : QMat ι κ) : HMat κ := ⟨M.adj * M, by simp⟩

/-- Gram form of the rows (`MM^*`; rank-at-most-one for a column vector). -/
def QMat.cov (M : QMat ι κ) : HMat ι := ⟨M * M.adj, by simp⟩

namespace HMat

@[simp] theorem mat_sq (M : QMat ι κ) : M.sq.mat = M.adj * M := rfl

@[simp] theorem mat_cov (M : QMat ι κ) : M.cov.mat = M * M.adj := rfl

/-- Real trace. -/
def tr (A : HMat ι) : ℝ := A.mat.tr

/-- Value of the quadratic form at a column vector. -/
def quad (A : HMat ι) (x : QCol ι) : ℝ := (x.adj * A.mat * x).tr

@[simp] theorem zero_quad (x : QCol ι) : (0 : HMat ι).quad x = 0 := by simp [quad]

@[simp] theorem add_quad (A B : HMat ι) (x : QCol ι) :
    (A+B).quad x = A.quad x + B.quad x := by simp [quad, QMat.mul_add, QMat.add_mul]

@[simp] theorem neg_quad (A : HMat ι) (x : QCol ι) :
    (-A).quad x = -A.quad x := by simp [quad]

@[simp] theorem sub_quad (A B : HMat ι) (x : QCol ι) :
    (A-B).quad x = A.quad x - B.quad x := by simp [sub_eq_add_neg]

@[simp] theorem smul_quad (t : ℝ) (A : HMat ι) (x : QCol ι) :
    (t • A).quad x = t * A.quad x := by simp [quad]

@[simp] theorem quad_zero (A : HMat ι) : A.quad 0 = 0 := by simp [quad]

/-- Loewner preorder (proved antisymmetric later). -/
instance : Preorder (HMat ι) := Preorder.lift quad

variable {A B : HMat ι}

theorem le_iff : A ≤ B ↔ ∀ x, A.quad x ≤ B.quad x := Iff.rfl

theorem quad_le (h : A ≤ B) (x) : A.quad x ≤ B.quad x := h x

theorem nonneg_iff : 0 ≤ A ↔ ∀ x, 0 ≤ A.quad x := by simp [le_iff]

theorem quad_nonneg (h : 0 ≤ A) (x) : 0 ≤ A.quad x := nonneg_iff.mp h x

instance : IsOrderedAddMonoid (HMat ι) :=
  Function.Injective.isOrderedAddMonoid quad
    (fun A B => funext (add_quad A B)) Iff.rfl

instance : PosSMulMono ℝ (HMat ι) where
  smul_le_smul_of_nonneg_left t ht A B h x := by
    rw [smul_quad, smul_quad]
    exact mul_le_mul_of_nonneg_left (quad_le h x) ht

/-- Positive definite (not the strict Loewner preorder inequality `0 < A`). -/
def PosDef (A : HMat ι) : Prop :=
  ∀ ⦃x⦄, x ≠ 0 → 0 < A.quad x

theorem PosDef.nonneg (h : A.PosDef) : 0 ≤ A := by
  refine nonneg_iff.mpr fun x => ?_
  by_cases hx : x = 0
  · simp [hx]
  exact (h hx).le

/-- Positive definite on a finite set of axes (does *not* imply `A.On s`). -/
def PosDefOn (A : HMat ι) (s : Finset ι) : Prop :=
  ∀ ⦃x : QCol ι⦄, x.Rows s → x ≠ 0 → 0 < A.quad x

end HMat
end OAI.NumberTheory.BSD.RADCOM

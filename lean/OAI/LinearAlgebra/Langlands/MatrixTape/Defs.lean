module

public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix tapes

Flattened arrays with a variable number of square matrix blocks. The `col` and
`row` vectors are normalized separately; both are vectors (coordinate arrays), not
linear maps. `row` uses trace pairing: i.e. the matrix transposed. Callers with
representations typically supply the **inverse** matrix to `row`.

No norm or arithmetic needed for this file.
-/

@[expose] public section

namespace OAI.LinearAlgebra.Langlands.MatrixTape

variable {ι R : Type*}

/-- Coordinates for a matrix tape, (block; row, column). -/
abbrev Shape (d : ι → ℕ) := Σ i, Fin (d i) × Fin (d i)

/-- Block matrices, using the usual pointwise algebraic structure. -/
abbrev Blocks (d : ι → ℕ) (R : Type*) := (i : ι) → Matrix (Fin (d i)) (Fin (d i)) R

variable {d : ι → ℕ}

/-- Flatten block matrices to tape. -/
def flat (M : Blocks d R) : Shape d → R := fun i => M i.1 i.2.1 i.2.2

/-- Undo `flat`. -/
def unflat (x : Shape d → R) : Blocks d R := fun i => Matrix.of fun a b => x ⟨i, a, b⟩

@[simp] theorem flat_mk (M : Blocks d R) (i j) :
    flat M ⟨i, j⟩ = M i j.1 j.2 := rfl

@[simp] theorem unflat_apply (x : Shape d → R) (i a b) :
    unflat x i a b = x ⟨i, a, b⟩ := rfl

@[simp] theorem flat_unflat (x : Shape d → R) : flat (unflat x) = x := rfl

@[simp] theorem unflat_flat (M : Blocks d R) : unflat (flat M) = M := rfl

@[simp] theorem flat_inj {M N : Blocks d R} : flat M = flat N ↔ M = N :=
  ⟨fun h => congrArg unflat h, congrArg flat⟩

@[simp] theorem unflat_inj {x y : Shape d → R} : unflat x = unflat y ↔ x = y :=
  ⟨fun h => congrArg flat h, congrArg unflat⟩

variable [CommSemiring R]

/-- To supply a hidden column, multiply blocks by `α`. -/
def col (α : ι → R) (M : Blocks d R) : Shape d → R :=
  flat (fun i => α i • M i)

/-- For an exposed row read by dot product, transpose and multiply by `β`. -/
def row (β : ι → R) (M : Blocks d R) : Shape d → R :=
  flat (fun i => β i • (M i).transpose)

@[simp] theorem col_mk (α : ι → R) (M : Blocks d R) (i j) :
    col α M ⟨i, j⟩ = α i * M i j.1 j.2 := rfl

@[simp] theorem row_mk (β : ι → R) (M : Blocks d R) (i j) :
    row β M ⟨i, j⟩ = β i * M i j.2 j.1 := rfl

@[simp] theorem unflat_col (α : ι → R) (M : Blocks d R) (i) :
    unflat (col α M) i = α i • M i := rfl

@[simp] theorem unflat_row (β : ι → R) (M : Blocks d R) (i) :
    unflat (row β M) i = β i • (M i).transpose := rfl

/-- Flattening linear equivalence. -/
def flatEquiv : Blocks d R ≃ₗ[R] (Shape d → R) where
  toFun := flat
  invFun := unflat
  left_inv := unflat_flat
  right_inv := flat_unflat
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem flatEquiv_apply (M : Blocks d R) : flatEquiv M = flat M := rfl

@[simp] theorem flatEquiv_symm_apply (x : Shape d → R) :
    flatEquiv.symm x = unflat x := rfl

/-- Left multiplication by block matrices. -/
def left (M : Blocks d R) : (Shape d → R) →ₗ[R] Shape d → R :=
  flatEquiv.conj (LinearMap.mulLeft R M)

/-- Right multiplication by block matrices. -/
def right (M : Blocks d R) : (Shape d → R) →ₗ[R] Shape d → R :=
  flatEquiv.conj (LinearMap.mulRight R M)

@[simp] theorem left_flat (M N : Blocks d R) : left M (flat N) = flat (M*N) := rfl

@[simp] theorem right_flat (M N : Blocks d R) : right M (flat N) = flat (N*M) := rfl

@[simp] theorem unflat_left (M : Blocks d R) (x : Shape d → R) :
    unflat (left M x) = M * unflat x := rfl

@[simp] theorem unflat_right (M : Blocks d R) (x : Shape d → R) :
    unflat (right M x) = unflat x * M := rfl

theorem left_mul (M N : Blocks d R) (x : Shape d → R) :
    left (M*N) x = left M (left N x) := by
  rw [← unflat_inj]
  simp only [unflat_left, mul_assoc]

theorem right_mul (M N : Blocks d R) (x : Shape d → R) :
    right (M*N) x = right N (right M x) := by
  rw [← unflat_inj]
  simp only [unflat_right, mul_assoc]

@[simp] theorem left_one (x : Shape d → R) : left 1 x = x := by
  rw [← unflat_inj, unflat_left, one_mul]

@[simp] theorem right_one (x : Shape d → R) : right 1 x = x := by
  rw [← unflat_inj, unflat_right, mul_one]

@[simp] theorem left_col (M N : Blocks d R) (α : ι → R) :
    left M (col α N) = col α (M*N) := by
  rw [← unflat_inj]
  funext i
  rw [unflat_left, Pi.mul_apply, unflat_col, unflat_col, Pi.mul_apply, mul_smul_comm]

@[simp] theorem right_col (M N : Blocks d R) (α : ι → R) :
    right M (col α N) = col α (N*M) := by
  rw [← unflat_inj]
  funext i
  rw [unflat_right, Pi.mul_apply, unflat_col, unflat_col, Pi.mul_apply, smul_mul_assoc]

variable [Fintype ι]

theorem row_dotProduct (β : ι → R) (M : Blocks d R) (x : Shape d → R) :
    row β M ⬝ᵥ x = ∑ i, β i * Matrix.trace (M i * unflat x i) := by
  simp only [dotProduct, Fintype.sum_sigma, Fintype.sum_prod_type, row_mk, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, unflat_apply, Finset.mul_sum, mul_assoc]
  congr 1
  ext
  exact Finset.sum_comm

theorem row_dotProduct_left (β : ι → R) (M N : Blocks d R) (x : Shape d → R) :
    row β M ⬝ᵥ left N x = row β (M*N) ⬝ᵥ x := by
  simp only [row_dotProduct, unflat_left, Pi.mul_apply, mul_assoc]

theorem row_dotProduct_right (β : ι → R) (M N : Blocks d R) (x : Shape d → R) :
    row β M ⬝ᵥ right N x = row β (N*M) ⬝ᵥ x := by
  simp only [row_dotProduct, unflat_right, Pi.mul_apply, ← mul_assoc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.trace_mul_comm, mul_assoc]

theorem row_dotProduct_col (β α : ι → R) (M N : Blocks d R) :
    row β M ⬝ᵥ col α N = ∑ i, β i * α i * Matrix.trace (M i * N i) := by
  simp only [row_dotProduct, unflat_col, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
    mul_assoc]

end OAI.LinearAlgebra.Langlands.MatrixTape

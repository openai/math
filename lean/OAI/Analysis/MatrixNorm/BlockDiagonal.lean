module

public import OAI.Analysis.MatrixNorm

/-!
# Block diagonal matrices with the block index first

Reindexing `Matrix.blockDiagonal` puts the block index in the first coordinate
of both the rows and columns. The ℓ² operator norm is the maximum of the
norms of the blocks.
-/

@[expose] public noncomputable section
namespace OAI.Analysis.MatrixNorm

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι X Y Z K : Type*} [DecidableEq ι]

/-- Diagonal blocks, indexing family on the left. -/
def rowBlockDiagonal [Zero K] (f : ι → Matrix X Y K) : Matrix (ι × X) (ι × Y) K :=
  reindex (Equiv.prodComm ..) (Equiv.prodComm ..) (blockDiagonal f)

lemma rowBlockDiagonal_apply [Zero K] (f : ι → Matrix X Y K) (x y) :
    rowBlockDiagonal f x y = if x.1 = y.1 then f x.1 x.2 y.2 else 0 :=
  blockDiagonal_apply ..

@[simp] lemma rowBlockDiagonal_same [Zero K] (f : ι → Matrix X Y K) (i x y) :
    rowBlockDiagonal f (i,x) (i,y) = f i x y := by
  simp [rowBlockDiagonal_apply]

lemma rowBlockDiagonal_const [MulZeroOneClass K] (A : Matrix X Y K) :
    rowBlockDiagonal (fun _ : ι => A) = 1 ⊗ₖ A :=
  (one_kronecker A).symm

lemma rowBlockDiagonal_one [Semiring K] [DecidableEq X] :
    rowBlockDiagonal (fun _ : ι => (1 : Matrix X X K)) = 1 := by
  rw [rowBlockDiagonal_const, one_kronecker_one]

lemma rowBlockDiagonal_add [AddZeroClass K] (f g : ι → Matrix X Y K) :
    rowBlockDiagonal (fun i => f i + g i) = rowBlockDiagonal f + rowBlockDiagonal g := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [rowBlockDiagonal_apply]
  split_ifs <;> simp

lemma rowBlockDiagonal_mul [Semiring K] [Fintype ι] [Fintype Y]
    (f : ι → Matrix X Y K) (g : ι → Matrix Y Z K) :
    rowBlockDiagonal (fun i => f i * g i) = rowBlockDiagonal f * rowBlockDiagonal g := by
  simp only [rowBlockDiagonal, blockDiagonal_mul, reindex_apply, submatrix_mul_equiv]

lemma l2_norm_rowBlockDiagonal [RCLike K] [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : ι → Matrix X Y K) : ‖rowBlockDiagonal f‖ = ‖f‖ := by
  rw [rowBlockDiagonal, l2_opNorm_reindex, l2_opNorm_blockDiagonal]

end OAI.Analysis.MatrixNorm

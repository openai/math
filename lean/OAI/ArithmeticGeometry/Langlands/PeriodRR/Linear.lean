module

public import OAI.ArithmeticGeometry.Langlands.PeriodRR.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrix helpers
* Minor selection
* Block diagonals
* Kronecker products
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.PeriodRR

open Matrix
open scoped Kronecker

variable {K : Type} [Field K] {n m p q : Type}

section Minor

variable [Fintype n] [DecidableEq n]

theorem unit_of_span {s : Set (n → K)} (h : Submodule.span K s = ⊤) :
    ∃ X : Matrix n n K, UnitMat X ∧ ∀ j, X.col j ∈ s := by
  let b := Module.Basis.ofSpan h.ge
  let c := b.reindex (b.indexEquiv (Pi.basisFun K n))
  refine ⟨Matrix.of (fun i j => c j i),
    UnitMat.iff.mpr (linearIndependent_cols_iff_isUnit.mp c.linearIndependent), fun j => ?_⟩
  change c j ∈ s
  rw [Module.Basis.reindex_apply]
  exact Module.Basis.ofSpan_subset h.ge ⟨_, rfl⟩

theorem minor_cols [Fintype m] {X : Matrix n m K} {Y : Matrix m n K}
    (h : X * Y = 1) : ∃ f, UnitMat (X.submatrix id f) := by
  have hs : Submodule.span K (Set.range X.col) = ⊤ := by
    rw [← range_mulVecLin]
    apply top_unique
    intro v _
    refine ⟨Y *ᵥ v, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, h, one_mulVec]
  obtain ⟨M, hm, h⟩ := unit_of_span hs
  choose f hf using h
  exact ⟨f, by rwa [show X.submatrix id f = M from Matrix.ext fun i j => congrFun (hf j) i]⟩

theorem UnitMat.transpose {X : Matrix n n K} (h : UnitMat X) :
    UnitMat Xᵀ := by rwa [UnitMat, det_transpose]

theorem minor_rows [Fintype m] {X : Matrix n m K} {Y : Matrix m n K}
    (h : X * Y = 1) : ∃ f, UnitMat (Y.submatrix f id) := by
  obtain ⟨f,hf⟩ := minor_cols (show Yᵀ * Xᵀ = 1 from by rw [← transpose_mul, h, transpose_one])
  exact ⟨_, hf.transpose⟩

end Minor

section

variable {R : Subring K}
variable {X : Matrix n m K} {Y : Matrix p q K}

theorem Lives.transpose (h : Lives R X) : Lives R Xᵀ :=
  fun i j => h j i

theorem Lives.blocks {Z : Matrix n q K} {W : Matrix p m K}
    (hx : Lives R X) (hz : Lives R Z) (hw : Lives R W) (hy : Lives R Y) :
    Lives R (fromBlocks X Z W Y) := by
  rintro (i|i) (j|j)
  · exact hx i j
  · exact hz i j
  · exact hw i j
  · exact hy i j

def block (X : Matrix n m K) (Y : Matrix p q K) :=
  fromBlocks X 0 0 Y

theorem Lives.block (hx : Lives R X) (hy : Lives R Y) :
    Lives R (block X Y) :=
  hx.blocks .zero .zero hy

theorem Lives.tensor (hx : Lives R X) (hy : Lives R Y) :
    Lives R (X ⊗ₖ Y) :=
  fun i j => R.mul_mem (hx i.1 j.1) (hy i.2 j.2)

theorem block_one [DecidableEq n] [DecidableEq m] :
    block (1 : Matrix n n K) (1 : Matrix m m K) = 1 := fromBlocks_one

variable (X Y)

theorem map_zero_mat (σ : K →+* K) : (0 : Matrix n m K).map σ = 0 :=
  Matrix.ext fun _ _ => map_zero σ

theorem block_map (σ : K →+* K) :
    (block X Y).map σ = block (X.map σ) (Y.map σ) := by
  rw [block, fromBlocks_map, map_zero_mat, map_zero_mat, block]

theorem tensor_map (σ : K →+* K) :
    (X ⊗ₖ Y).map σ = X.map σ ⊗ₖ Y.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _

variable [Fintype m] [Fintype q] {m' q' : Type}

theorem block_mul (A : Matrix m m' K) (B : Matrix q q' K) :
    block X Y * block A B = block (X * A) (Y * B) := by
  simp only [block, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero]

theorem tensor_mul (A : Matrix m m' K) (B : Matrix q q' K) :
    (X ⊗ₖ Y) * (A ⊗ₖ B) = (X * A) ⊗ₖ (Y * B) :=
  (mul_kronecker_mul ..).symm

end

end OAI.ArithmeticGeometry.Langlands.PeriodRR

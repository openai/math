module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.Parse.Operations
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Field calculations: matrix operations

By importing this file, enable operations on real matrices in the common field
tactics, **assuming elementwise norm**. See also the usual FastInstances scopes
and `sb_fix_matrix`.

Prefer `Matrix.of` to construct a matrix (rather than passing a function where
one is expected).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.OpMatrix

set_option autoImplicit false

public section
open SmoothBranching
open scoped Parse Extensions.Matrix

open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {m n p : Type} [Fintype m] [Fintype n] [Fintype p]

@[jet_rule] lemma mul :
    Bilinear (HMul.hMul : Matrix m n ℝ → Matrix n p ℝ → Matrix m p ℝ) :=
  isBoundedBilinearMap_matrix_mul

@[jet_rule] lemma mulVec : Bilinear (Matrix.mulVec : Matrix m n ℝ → _) :=
  isBoundedBilinearMap_matrix_mulVec

@[jet_rule] lemma vecMul :
    Bilinear (Matrix.vecMul : (m → ℝ) → Matrix m n ℝ → _) :=
  isBoundedBilinearMap_of_linear (Matrix.vecMulBilin (m := m) (n := n) (A := ℝ) ℝ ℝ)

@[jet_rule] lemma vecMulVec :
    Bilinear (Matrix.vecMulVec : (m → ℝ) → (n → ℝ) → _) := by
  apply Parse.bilinear
  constructor <;> intros <;> ext <;>
    simp [Matrix.vecMulVec, add_mul, mul_add, mul_assoc, mul_left_comm]

@[jet_rule] lemma ofFun : Linear (Matrix.of : (m → n → ℝ) → _) :=
  IsBoundedLinearMap.id

@[jet_rule] lemma row : Linear (Matrix.row : Matrix m n ℝ → _) :=
  IsBoundedLinearMap.id

@[jet_rule] lemma transpose : Linear (Matrix.transpose : Matrix m n ℝ → _) :=
  (Matrix.transposeLinearEquiv m n ℝ ℝ).toLinearMap.toContinuousLinearMap.isBoundedLinearMap

@[jet_rule] lemma col : Linear (Matrix.col : Matrix m n ℝ → _) :=
  transpose

@[jet_rule] lemma trace : Linear (Matrix.trace : Matrix n n ℝ → _) :=
  (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap.isBoundedLinearMap

@[jet_rule] lemma diag : Linear (Matrix.diag : Matrix n n ℝ → _) :=
  (Matrix.diagLinearMap n ℝ ℝ).toContinuousLinearMap.isBoundedLinearMap

variable [DecidableEq n]

@[jet_rule] lemma diagonal : Linear (Matrix.diagonal : (n → ℝ) → _) :=
  (Matrix.diagonalLinearMap n ℝ ℝ).toContinuousLinearMap.isBoundedLinearMap

@[jet_rule] lemma det : ContDiff ℝ ∞ (Matrix.det : Matrix n n ℝ → _) :=
  contDiff_det

@[jet_rule] lemma adjugate : ContDiff ℝ ∞ (Matrix.adjugate : Matrix n n ℝ → _) :=
  contDiff_adjugate

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Jet.OpMatrix

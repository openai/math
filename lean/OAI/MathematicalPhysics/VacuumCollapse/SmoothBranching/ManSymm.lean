module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Symmetrization of matrices
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Matrix

variable {ι : Type*}

/-- Project real matrices onto symmetric matrices. -/
def symmMat : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ := by
  let T : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
    ⟨(transposeLinearEquiv ι ι ℝ ℝ).toLinearMap, continuous_id.matrix_transpose⟩
  exact (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ + T)

theorem symmMat_apply (A : Matrix ι ι ℝ) :
    symmMat A = (2⁻¹ : ℝ) • (A + Aᵀ) := rfl

theorem transpose_symmMat (A : Matrix ι ι ℝ) :
    (symmMat A)ᵀ = symmMat A := by
  rw [symmMat_apply, transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem isSymm_symmMat (A : Matrix ι ι ℝ) : (symmMat A).IsSymm := transpose_symmMat A

theorem symmMat_of_isSymm {A : Matrix ι ι ℝ} (h : A.IsSymm) : symmMat A = A := by
  rw [symmMat_apply, h.eq, ← two_smul ℝ A, inv_smul_smul₀]
  exact two_ne_zero

theorem symmMat_symmMat (A : Matrix ι ι ℝ) : symmMat (symmMat A) = symmMat A :=
  symmMat_of_isSymm (isSymm_symmMat A)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

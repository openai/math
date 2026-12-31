module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxialK

/-!
# Axial motions and reversal as Euclidean motions

Links between the conventions in WKB symmetry and in axial geometry.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped Matrix

variable [Zoom] (a b : K) (x : K4)

theorem azMat_eq_rotM : azMat b = AxK.rotM b := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> rfl

theorem azMat_mulVec_eq_rot : azMat b *ᵥ x = AxK.rot b x := by
  rw [azMat_mulVec]
  funext i; fin_cases i <;> rfl

theorem pos_az_eq : (az a b).pos x = AxK.shiftT a (AxK.rot b x) := by
  rw [pos_az]
  funext i; fin_cases i <;> rfl

theorem pos_az_rot : (az 0 b).pos x = AxK.rot b x := by
  rw [pos_az, add_zero]
  funext i; fin_cases i <;> rfl

theorem pos_az_shift : (az a 0).pos x = AxK.shiftT a x := by
  rw [pos_az_eq, ← azMat_mulVec_eq_rot, azMat_zero, Matrix.one_mulVec]

/-- Reversal. -/
def rev : Iso where
  m := AxK.revM
  a := 0
  orth := by
    rw [AxK.revM, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i; fin_cases i <;> simp

@[simp] theorem m_rev : rev.m = AxK.revM := rfl
@[simp] theorem a_rev : rev.a = 0 := rfl

theorem pos_rev : rev.pos x = AxK.rev x := by
  rw [pos, a_rev, add_zero, m_rev, AxK.revM]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp [AxK.rev]

@[simp] theorem symm_rev : rev.symm = rev := by
  apply ext
  · rw [m_symm, m_rev, AxK.revM, Matrix.diagonal_transpose]
  · simp

@[simp] theorem rev_trans_rev : rev.trans rev = ident := by
  simpa only [symm_rev] using rev.trans_symm

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso

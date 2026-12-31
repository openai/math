module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDECholesky

/-!
# Slice-adapted coframe

On the locus of metrics with spacelike coordinate slices. This gives a regular
choice of Lorentz coframe sending the unit slice normal to the first coordinate
vector. Its spatial columns depend only on the spatial metric via Cholesky.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open Matrix

sb_fix_matrix

variable {m : ℕ} {g : Mat (m+1) (m+1)}

/-- Lorentz coframe adapted to the time coordinate. -/
def sliceCoframe (g : Mat (m+1) (m+1)) : Mat (m+1) (m+1) :=
  let c := cholesky (sliceMetric g)
  Matrix.of (Fin.cons (Pi.single 0 (sliceLapse g))
    (fun i => tx ((c *ᵥ sliceShift g) i) (c i)))

section
variable (g)

lemma sliceCoframe_zero :
    sliceCoframe g 0 = Pi.single 0 (sliceLapse g) := rfl

lemma sliceCoframe_spatial (j : Fin m) :
    (sliceCoframe g).col j.succ = tx 0 ((cholesky (sliceMetric g)).col j) := by
  funext i
  cases i using Fin.cases <;> simp [sliceCoframe, Pi.single_eq_of_ne]

lemma sliceCoframe_mulVec (v : V (m+1)) :
    sliceCoframe g *ᵥ v = tx (sliceLapse g * v 0)
      (cholesky (sliceMetric g) *ᵥ (sp v + v 0 • sliceShift g)) := by
  rw [mulVec_add, mulVec_smul]
  funext i
  cases i using Fin.cases with
  | zero =>
      rw [tx_zero, mulVec, sliceCoframe_zero, single_dotProduct]
  | succ i =>
      rw [tx_succ, mulVec, dotProduct, Fin.sum_univ_succ]
      simp only [sliceCoframe, of_apply, Fin.cons_succ, tx_zero, tx_succ,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [add_comm, mul_comm _ (v 0)]
      rfl

lemma det_sliceCoframe :
    (sliceCoframe g).det = sliceLapse g * (cholesky (sliceMetric g)).det := by
  rw [det_succ_row_zero, Fin.sum_univ_succ]
  simp_rw [sliceCoframe_zero]
  have e : (sliceCoframe g).submatrix Fin.succ Fin.succ = cholesky (sliceMetric g) := by
    ext
    simp [sliceCoframe]
  simp [Pi.single_eq_of_ne, e]

end

lemma sliceCoframe_eta (m : ℕ) : sliceCoframe (eta (m+1)) = 1 := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [sliceCoframe, sliceMetric_eta, sliceShift_eta, sliceLapse_eta,
      cholesky_one, Matrix.one_apply, Pi.single_eq_of_ne, Ne.symm (Fin.succ_ne_zero _)]

namespace Sliced
open SmoothBranching.Extensions
variable (h : Sliced g)
include h

lemma sliceCoframe_pull : pull (eta (m+1)) (sliceCoframe g) = g := by
  apply bil_ext
  intro v w
  rw [bil_pull, sliceCoframe_mulVec, sliceCoframe_mulVec, bil_eta_tx, ← bil_one, ← bil_pull,
    pull, mul_one, cholesky_spec h.sliceMetric_posDef, h.bil_decomp]
  ring

lemma sliceCoframe_normal : sliceCoframe g *ᵥ sliceNormal g = Pi.single 0 1 := by
  apply smul_right_injective _ h.lapse_pos.ne'
  dsimp only
  rw [← mulVec_smul, ← h.sliceFlow_eq, sliceCoframe_mulVec, h.sliceFlow_zero,
      h.sliceFlow_eq_tx, sp_tx, one_smul, neg_add_cancel, mulVec_zero, mul_one]
  funext i
  cases i using Fin.cases <;> simp [Pi.single_eq_of_ne]

lemma det_sliceCoframe_pos : 0 < (sliceCoframe g).det := by
  rw [det_sliceCoframe]
  exact mul_pos h.lapse_pos (det_cholesky_pos h.sliceMetric_posDef)

lemma contDiffAt_sliceCoframe {k : ℕ∞ω} : ContDiffAt ℝ k sliceCoframe g := by
  have gi : ContDiffAt ℝ k id g := contDiffAt_id
  have hc := (contDiffAt_cholesky h.sliceMetric_posDef).comp g gi.sliceMetric
  apply contDiffAt_matrix.mpr
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [sliceCoframe, Pi.single_eq_of_ne, contDiffAt_const]
  · exact gi.sliceLapse h
  · exact contDiffAt_pi.mp (hc.matrix_mulVec (gi.sliceShift h)) _
  · exact hc.matrix_elem _ _

end Sliced

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

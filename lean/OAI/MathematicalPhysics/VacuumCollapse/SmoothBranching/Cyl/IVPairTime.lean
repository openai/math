module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoords
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-! Time reversal in chamber coordinates. -/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix ContDiff

/-- Pure coordinate time reversal (as in `PRS.Mirror.timeFlip`). -/
def revT (p : V 4) := tx (-p 0) (sp p)

@[simp] lemma revT_tx (t : ℝ) (x : V 3) : revT (tx t x) = tx (-t) x := by simp [revT]
@[simp] lemma revT_zero (p : V 4) : revT p 0 = -p 0 := rfl
@[simp] lemma sp_revT (p : V 4) : sp (revT p) = sp p := by simp [revT]
@[simp] lemma revT_revT (p : V 4) : revT (revT p) = p := by simp [revT]

lemma revT_add (p q : V 4) : revT (p + q) = revT p + revT q := by
  simp only [revT, sp_add, Pi.add_apply, neg_add, tx_add]

lemma contDiff_revT : ContDiff ℝ ∞ revT := by
  unfold revT
  exact (txCLE 3).contDiff.comp ((contDiff_apply ℝ ℝ 0).neg.prodMk contDiff_sp)

def revM := eta 4

lemma mul_revM_sq : revM * revM = 1 := eta_mul_eta _

lemma mulVec_revM (v : V 4) : revM *ᵥ v = revT v := by
  ext i
  rw [revM, eta_mulVec_apply]
  cases i using Fin.cases <;> simp [revT, sp_apply]

lemma jac_revT (x : V 4) : jacmat revT x = revM := by
  have e : revT = matCL 4 4 revM := funext (fun v => (mulVec_revM v).symm)
  apply (matCL 4 4).injective
  rw [matCL_jacmat, e, ContinuousLinearMap.fderiv]

lemma transpose_revM : revMᵀ = revM := isSymm_eta _

lemma inv_revM : revM⁻¹ = revM := inv_eta _

lemma det_revM_ne : revM.det ≠ 0 := by
  intro e
  apply one_ne_zero (α := ℝ)
  rw [← Matrix.det_one (n := Fin 4), ← mul_revM_sq, Matrix.det_mul, e, mul_zero]

lemma fderiv_revT (x v : V 4) : fderiv ℝ revT x v = revT v := by
  rw [← jacmat_mulVec, jac_revT, mulVec_revM]

def revMet (g : V 4 → Mat 4 4) (x : V 4) : Mat 4 4 :=
  pull (g (revT x)) revM

@[simp] lemma revMet_revMet (g : V 4 → Mat 4 4) : revMet (revMet g) = g := by
  funext x
  rw [revMet, revMet, revT_revT, ← pull_mul, mul_revM_sq, pull_one]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl

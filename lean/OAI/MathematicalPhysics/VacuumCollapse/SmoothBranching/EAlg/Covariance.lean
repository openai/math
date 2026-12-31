module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManKillingTransport
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceMore

/-!
# Proof of naturality in tensor density conventions

Here we establish the change-of-chart formulas for the Ma2.1 Euler,
Killing and Bianchi operators by passage to covariant tensors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

set_option autoImplicit false
noncomputable section

section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Matrix WJ _root_.Filter
open scoped _root_.ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

private theorem matPull (φ : X → X) (g : X → G) :
    (fun y => mat (pullMat (jacmat φ y) *ᵥ g (φ y))) =
      Coord.pullback φ (fun z => mat (g z)) :=
  funext fun _ => mat_pullMat ..

public theorem makeCovarianceAPI [CurvatureAPI] [GeometryAPI] : CovarianceAPI where
  killing_pullMat hφ hj hg hd hv := by
    apply mat_injective
    rw [mat_pullMat,
      killing_j1 ((pullMat_jac_cd hφ hg).differentiableAt one_ne_zero),
      killing_j1 (hg.differentiableAt one_ne_zero), matPull,
      Coord.symgrad_pullback hφ (mat_isMetricAt hg hd) hj (hv.differentiableAt one_ne_zero),
      Matrix.mul_smul, Matrix.smul_mul]
    rfl
  ein_pullMat hφ hj hg hd lam := by
    rw [ein_ricci (pullMat_jac_cd hφ hg) (det_ne_mat_pullMat hj hd), ein_ricci hg hd,
      matPull, (mat_isMetricAt hg hd).ricci_pullback hφ hj, Coord.pullback, pull,
      ten_pull_cov, mulVec_smul]
    refine congrArg ((2 : ℝ) • ·) ?_
    rw [← mulVec_smul, ← mulVec_sub, dewitt_pullMat hj]
  dvg_pullMat {φ x g t} hφ hj hg hd ht := by
    -- Represent t locally by covariant k.
    let k := fun z => (raise (g z))⁻¹ *ᵥ t z
    have hk : ContDiffAt ℝ 1 k (φ x) :=
      ((raise_cd hg hd).matrix_inv (raise_det hd)).matrix_mulVec ht
    have he : t =ᶠ[𝓝 (φ x)] (fun z => raise (g z) *ᵥ k z) := by
      filter_upwards [eventually_det_ne hg.continuousAt hd] with z hz
      exact (mv_inv (raise_det hz) _).symm
    have hjc : ContDiffAt ℝ 1 (jacmat φ) x := hφ.jacmat le_rfl
    have he' : (fun y => weigh (jacmat φ y) *ᵥ t (φ y)) =ᶠ[𝓝 x]
        (fun y => raise (pullMat (jacmat φ y) *ᵥ g (φ y)) *ᵥ pullMat (jacmat φ y) *ᵥ k (φ y)) := by
      filter_upwards [hjc.matrix_det.continuousAt.eventually_ne hj,
        hφ.continuousAt.eventually he] with y hy he
      rw [he, raise_pullMat hy]
    rw [j1_congr he, j1_congr he',
      dvg_raise ((pullMat_jac_cd hφ hg).differentiableAt one_ne_zero)
        ((pullMat_jac_cd hφ hk).differentiableAt one_ne_zero) (det_ne_mat_pullMat hj hd),
      dvg_raise (hg.differentiableAt one_ne_zero) (hk.differentiableAt one_ne_zero) hd,
      matPull, matPull, (mat_isMetricAt hg hd).div_pullback hφ hj
        (mat.contDiff.contDiffAt.fun_comp _ hk), dvol_pullMat,
      mulVec_mulVec, inv_mat_pullMat_transpose hj, mulVec_smul, mulVec_mulVec, smul_smul]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.EAlg.makeCovarianceAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg

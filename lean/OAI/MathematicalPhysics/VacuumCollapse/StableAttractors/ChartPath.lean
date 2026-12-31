module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorMatDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-! # Straight-line variation of the identity chart

A path of pullback 2-tensors realizing the Lie derivative. Used to
differentiate naturality / chart covariance identities.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ChartPath

set_option autoImplicit false

open Extensions
open scoped Accelerate FastAdditive

variable {d : ℕ} {v : X d → X d} {g : X d → Mat d} {x : X d} {k : ℕ∞}

def step (v : X d → X d) (t : ℝ) (x : X d) := x + t • v x

theorem step_zero : step v 0 = id := /-impl-/ by funext; simp [step]

theorem jac_step (hv : DifferentiableAt ℝ v x) (t : ℝ) :
    jac (step v t) x = Mat.one d + t • jac v x := /-impl-/ by
  have hd := (hasFDerivAt_id x).add (hv.hasFDerivAt.const_smul t)
  rw [← jac_id x]
  unfold jac
  rw [show step v t = id + t • v from rfl, hd.fderiv, fderiv_id]
  rfl

theorem step_reg (hv : CAt k v x) : CAt k (Function.uncurry (step v)) (0, x) := /-impl-/
  contDiffAt_snd.add (contDiffAt_fst.smul (hv.comp _ contDiffAt_snd))

theorem jac_step_reg (hv : CAt (k+1) v x) :
    CAt k (fun w => jac (step v w.1) w.2) (0, x) := /-impl-/
  Mat.clmEquiv.symm.contDiff.contDiffAt.comp _ ((step_reg hv).fderiv_snd le_rfl)

theorem path_reg (hv : CAt (k+1) v x) (hg : CAt k g x) :
    CAt k (fun w => pullMetric (step v w.1) g w.2) (0, x) := /-impl-/ by
  have h : CAt k g (step v 0 x) := by rwa [step_zero]
  refine CAt.pull ?_ (jac_step_reg hv)
  exact CAt.chain (f := Function.uncurry (step v)) h ((step_reg hv).lower le_self_add)

/-- Infinitesimal pullback. -/
theorem path_vel (hv : DifferentiableAt ℝ v x) (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun t => pullMetric (step v t) g x) (lie v g x) 0 := /-impl-/ by
  simp only [pullMetric, jac_step hv]
  unfold step
  have h := hg.along_line (v x)
  have j := hasDerivAt_affine (Mat.one d) (jac v x) 0
  have hd := (Mat.smooth_pull.differentiable (by simp) _).comp 0
    (h.differentiableAt.prodMk j.differentiableAt)
  refine hd.hasDerivAt.congr_deriv ?_
  dsimp only [Function.comp_def]
  rw [← pd_real, pd_pull _ h.differentiableAt j.differentiableAt, pd_real, pd_real,
    h.deriv, j.deriv, fderiv_eq_sum]
  simp only [zero_smul, add_zero, Mat.pull_one, Mat.mm_one, Mat.tp_one, Mat.one_mm]
  funext i j
  simp [Mat.mm, Mat.tp, jac_apply, lie, Finset.sum_apply, Finset.sum_add_distrib, mul_comm]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ChartPath

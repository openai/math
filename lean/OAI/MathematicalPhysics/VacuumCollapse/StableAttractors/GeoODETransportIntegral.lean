module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJointIntegral -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections -- internal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- internal

/-!
# Transport identity on a strip
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Extensions

open Set intervalIntegral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {k : ℕ∞} {x : E} {a b : ℝ} {w : ℝ → ℝ} {f : E × ℝ → F}

/-- Derivative of a weighted average plus constant times the boundary
difference, as integral of the corresponding transport derivative. -/
theorem integrate_transport (hk : 1 ≤ k) (hw : Continuous w)
    (hf : ∀ t ∈ uIcc a b, ContDiffAt ℝ k f (x, t)) :
    ContDiffAt ℝ k (fun y => ∫ t in a..b, w t • f (y, t)) x ∧
    ∀ (v : E) (c : ℝ),
      ContinuousOn (fun t => fderiv ℝ f (x, t) (w t • v, c)) (uIcc a b) ∧
      fderiv ℝ (fun y => ∫ t in a..b, w t • f (y, t)) x v + c • (f (x, b) - f (x, a)) =
        ∫ t in a..b, fderiv ℝ f (x, t) (w t • v, c) := /-impl-/ by
  have joint (t) (ht : t ∈ uIcc a b) : Joint k (fun t y => w t • f (y, t)) t x :=
    (joint_const_space' hw).smul
      ((joint_id.prodMk (joint_const_space' continuous_id)).post (hf t ht))
  refine ⟨contDiffAt_intervalIntegral joint, fun v c => ?_⟩
  have nk : (k : WithTop ℕ∞) ≠ 0 := WithTop.coe_injective.ne (one_pos.trans_le hk).ne'
  have d t ht := (hf t ht).differentiableAt nk
  have fd : ContinuousOn (fun t => fderiv ℝ f (x, t)) (uIcc a b) := fun t ht =>
    (((hf t ht).continuousAt_fderiv nk).comp_of_eq
      (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  have vert : ContinuousOn (fun t => fderiv ℝ f (x, t) (0, 1)) (uIcc a b) :=
    fd.clm_apply continuousOn_const
  have tr : ContinuousOn (fun t => fderiv ℝ f (x, t) (w t • v, c)) (uIcc a b) :=
    fd.clm_apply ((hw.smul continuous_const).prodMk continuous_const).continuousOn
  refine ⟨tr, ?_⟩
  rw [fderiv_intervalIntegral_apply (fun t ht => (joint t ht).of_le hk),
    ← integral_eq_sub_of_hasDerivAt (fun t ht => (d t ht).along_right) vert.intervalIntegrable,
    ← integral_smul, ← eq_sub_iff_add_eq, ← integral_sub tr.intervalIntegrable]
  swap
  · exact vert.intervalIntegrable.smul c
  refine integral_congr fun t ht => ?_
  have i := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  have h := ((d t ht).hasFDerivAt.comp x i).const_smul (w t)
  refine (DFunLike.congr_fun h.fderiv v).trans ?_
  change w t • fderiv ℝ f (x, t) (v, 0) = _
  rw [show (w t • v, c) = w t • (v, (0:ℝ)) + c • (0, 1) by simp,
    map_add, map_smul, map_smul, add_sub_cancel_right]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

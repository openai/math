module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q.Common
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLocalInducedAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyInduced
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzCone
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Scaling and induced data

Relate slice data under scaling of lengths, allowing arbitrary
spacetime coordinate change (in [V] Q5 we apply this with
a scaled isotropic chart). See also scaling formulas for the Mid
setting in e.g. `Mid.slice_scaled`.

`rescaleData` reflects distance dilation by `D`: evaluate the
spatial metric and `D` times the second form at `D x`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {D : ℝ} {x : X 3} {F F' : X 3 → X 4} {g g' : X 4 → Mat 4}

private lemma dil_jac (c : ℝ) (x : X 3) :
    jac (fun y => c • y) x = c • Mat.one 3 := by
  apply Mat.ext_mv
  intro v
  rw [Mat.smul_mv, Mat.one_mv, jac_mv]
  change fderiv ℝ (c • id) x v = _
  rw [fderiv_const_smul differentiableAt_id, fderiv_id]
  rfl

private lemma dil_pull (c : ℝ) (x : X 3) (h : X 3 → Mat 3) :
    pullMetric (fun y => c • y) h x = c ^ 2 • h (c • x) := by
  rw [pullMetric, dil_jac]
  apply Mat.ext_bil
  intro v w
  simp [Mat.pull_bil, Mat.smul_mv, Mat.bil_smul_left, Mat.bil_smul_right, Mat.smul_bil, sq, mul_assoc]

/-- Rescaled data = induced data for slice composed with dilation
and ambient metric scaled by `D⁻²`. Only assume regularity
of the new slice. -/
lemma induced_dilate (hd : 0 < D)
    (he : (fun y => F' (D • y)) =ᶠ[𝓝 x] F)
    (hr : CAt 2 F x)
    (hg : MetricAt 1 g (F x))
    (ho : Temporal (g (F x)))
    (hp : (pullMetric F (D⁻¹ ^ 2 • g) x).PosDef) :
    (rescaleData D (induced F' g)).eval x = (induced F (D⁻¹ ^ 2 • g)).eval x := by
  have hc := inv_pos.mpr hd
  have hs := pow_pos hc 2
  let φ := fun y : X 3 => D⁻¹ • y
  have hφ : CAt 2 φ (D • x) := contDiffAt_id.const_smul D⁻¹
  have hj : (jac φ (D • x)).det ≠ 0 := by
    simp [φ, dil_jac, hd.ne']
  have e : φ (D • x) = x := inv_smul_smul₀ hd.ne' x
  have eq : F' =ᶠ[𝓝 (D • x)] F ∘ φ := by
    have ht : Tendsto φ (𝓝 (D • x)) (𝓝 x) := by
      simpa only [ContinuousAt, e] using hφ.continuousAt
    filter_upwards [ht.eventually he] with z hz
    simpa [φ, smul_inv_smul₀ hd.ne'] using hz
  -- Pull back by the inverse dilation, then cancel the tensor scaling.
  have p := induced_precomp (F := F) (τ := fun _ => dtCov) (g := D⁻¹ ^ 2 • g)
    hφ hj (e.symm ▸ hr) (e.symm ▸ hg.smul hs.ne') (e.symm ▸ ho.smul hs) (e.symm ▸ hp)
  rw [← induced_congr (τ := fun _ => dtCov) (τ' := fun _ => dtCov) eq EventuallyEq.rfl rfl,
    induced_scale hc, CData.eval_scale] at p
  simp only [CData.eval, CData.pull, φ, dil_pull, inv_smul_smul₀ hd.ne', Prod.mk.injEq] at p
  refine Prod.ext (smul_right_injective _ hs.ne' p.1) ?_
  apply smul_right_injective _ hs.ne'
  simpa only [rescaleData, CData.eval, smul_smul, sq, mul_assoc,
    inv_mul_cancel₀ hd.ne', mul_one] using p.2

/-- Relate slices via a scaled ambient chart `f` (primed variables are unscaled). -/
lemma induced_scaled_chart {f : X 4 → X 4} (hd : 0 < D)
    (he : (fun y => F' (D • y)) =ᶠ[𝓝 x] f ∘ F)
    (hm : (D ^ 2)⁻¹ • pullMetric f g' =ᶠ[𝓝 (F x)] g)
    (hf : CAt 2 f (F x))
    (hr : CAt 2 F x)
    (hg : MetricAt 1 g' (f (F x)))
    (ho : Temporal (g (F x)))
    (ho' : Temporal (g' (f (F x))))
    (hfut : ∀ v, Future (g (F x)) dtCov v →
      Future (g' (f (F x))) dtCov ((jac f (F x)).mv v))
    (hp : (pullMetric F g x).PosDef) :
    (rescaleData D (induced F' g')).eval x = (induced F g).eval x := by
  have hs := pow_pos (inv_pos.mpr hd) 2
  have hm' : pullMetric f (D⁻¹ ^ 2 • g') =ᶠ[𝓝 (F x)] g := by
    rwa [pullMetric_smul, inv_pow]
  have hp' : (pullMetric (f ∘ F) (D⁻¹ ^ 2 • g') x).PosDef := by
    rw [pullMetric, Function.comp_apply,
      jac_comp (hf.differentiableAt (by simp)) (hr.differentiableAt (by simp)), Mat.pull_mm]
    rw [pullMetric, ← hm'.self_of_nhds] at hp
    exact hp
  rw [induced_dilate hd he (hf.comp x hr) hg ho' hp']
  exact induced_postcomp hf hr (hg.smul hs.ne') ho (ho'.smul hs) hm'
    (fun v hv => (future_smul hs).mpr (hfut v hv)) hp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Q

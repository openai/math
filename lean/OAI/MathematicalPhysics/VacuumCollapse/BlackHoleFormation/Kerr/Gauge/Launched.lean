module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.CtrlExact
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge.FeedLow
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.ConnectionOps

/-!
# Launched gauges are parallel along threads
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

set_option autoImplicit false
noncomputable section

open SmoothBranching
open SmoothBranching.CEFE Kerr.Thread SmoothBranching.CEFE.Thread
open Filter Set
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed Topology ContDiff

/-- Covariant transport generator for gauge fields. -/
@[expose] def transport (z : V 4) : TAlg →L[ℝ] TAlg :=
  -(∑ i, X z i • Model.K z i)

/-- Derivative along a thread in terms of the covariant derivative. -/
lemma thread_deriv {f : V 4 → TAlg} {z : V 4} (hz : x z < 2)
    (hd : DifferentiableAt ℝ f z) :
    HasDerivAt (fun r => f (flow r z))
      (transport z (f z) + ∑ i, X z i • connPd Model.K i f z) 0 := by
  rw [sum_smul_connPd, transport, neg_apply,
    add_comm (fderiv ℝ f z _), neg_add_cancel_left]
  have hd' : HasFDerivAt f (fderiv ℝ f z) (flow 0 z) := (flow_zero z).symm ▸ hd.hasFDerivAt
  exact hd'.comp_hasDerivAt 0 (hasDerivAt_flow_zero hz)

variable [Ctrl] [CtrlExact]

lemma launched_deriv (T : ℝ) {z : V 4} (hz : x z ∈ Icc (-0.05) 0.8) (α : Snapshot) :
    HasDerivAt (fun r => launched (flow r z 0 - T) (flow r z) α)
      (transport z (launched (z 0 - T) z α)) 0 := by
  have hx : x z < 2 := hz.2.trans_lt (by norm_num)
  have hev : ∀ᶠ r in 𝓝 (0:ℝ), shift r (x z) < 2 :=
    (hasDerivAt_shift _ _).continuousAt.eventually
      (gt_mem_nhds ((shift_zero _).trans_lt hx))
  simp only [transport, launched, neg_apply, sum_apply, smul_apply]
  refine (CtrlExact.carry_deriv _ _ hz _).congr_of_eventuallyEq ?_
  filter_upwards [hev] with r hr
  rw [flow_flow _ hx hr, flow_time, add_sub_right_comm,
    neg_add_rev, add_comm (-r), add_assoc, neg_add_cancel, add_zero]

lemma launched_parallel [CtrlLow] (T : ℝ) {z : V 4} (hz : x z ∈ Icc (-0.05) 0.8)
    {α : Snapshot} (ha : ∀ y ∈ belt 0.01, ContDiffAt ℝ ∞ α y) :
    ∑ i, X z i • connPd Model.K i (fun y => launched (y 0 - T) y α) z = 0 := by
  have hx : x z < 2 := hz.2.trans_lt (by norm_num)
  have hd := (cd_launched T hx ha).differentiableAt (by simp)
  exact (add_eq_left).mp ((thread_deriv hx hd).unique (launched_deriv T hz α))

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Gauge

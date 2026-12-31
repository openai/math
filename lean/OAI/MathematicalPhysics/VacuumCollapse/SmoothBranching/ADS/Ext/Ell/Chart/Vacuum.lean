module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Spot.Man

/-!
# Vacuum equations on the model pair

In all charts — actual exterior, normalized exterior when on the overlap,
and Wick — Kerr gives a vacuum solution. In particular, the reduced
Ricci with the same background metric is zero. We give the spot version
of these facts, applicable even in the complex formulation. The key
transfer to the bolt uses linkedness of natural operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Ax Filter Engine EE.Spot Cal

attribute [local instance] laws_real

variable {a : ℝ} {p y : V 4}

/-- Reduced Ricci with the same metric background simplifies exactly to Ricci. -/
lemma reduced_self [GaugeTheory] {𝕜 : Type} [RCLike 𝕜] {g : V 4 → Rank.m.Ten 𝕜}
    (h : IsMetricAt g p) :
    ReducedRic g g p = ricci g p := by
  have w : DeT.w g g = 0 := by
    funext q
    rw [DeT.w, sub_self, show DeT.trace (g q)⁻¹ 0 = 0 from funext fun _ => by simp [DeT.trace],
      Matrix.mulVec_zero, Pi.zero_apply]
  rw [reducedRic_eq h h, DeT.red, w, sub_zero, ←symD_eq (v := 0) h.nice (niceV.const _),
    symD_zero, sub_zero]

variable [Kerr.BLTheory]

lemma base_spot (ha : |a| < 1) (hp : p ∈ extDom) : IsMetricAt (base a) p :=
  ⟨niceM_real.mpr ((isOpen_extDom.eventually_mem hp).mono fun _ h =>
    (metric_base ha h).contDiffAt), (metric_base ha hp).eventually_isSymm,
    (metric_base ha hp).det_ne⟩

lemma normalized_spot (ha : |a| < 1) (hp : p ∈ extDom) : IsMetricAt (model a).1 p :=
  ⟨niceM_real.mpr ((isOpen_extDom.eventually_mem hp).mono fun _ h =>
    (model_metric ha h).contDiffAt), (model_metric ha hp).eventually_isSymm,
    (model_metric ha hp).det_ne⟩

lemma base_ricci [CurvatureAPI] (ha : |a| < 1) (hp : p ∈ extDom) : ricci (base a) p = 0 := by
  rw [ricci_real (base_spot ha hp).nice (metric_base ha hp).det_ne, ricci_base ha hp]

variable [ChartTheory]

lemma wick_spot (ha : |a| < 1) (hy : y ∈ wickDom) : IsMetricAt (model a).2 y :=
  spot_metric ((model_input ha).complex y hy) ((isOpen_wickDom.eventually_mem hy).mono
    fun _ h => (model_regular ha).wick_cd _ h)

variable [CurvatureAPI] [GaugeTheory]

omit [ChartTheory] in
lemma model_eq_real (ha : |a| < 1) (hp : p ∈ extDom) :
    (pairOp ReducedRic ReducedRic a (model a) (model a)).1 p = 0 := by
  simp only [pairOp, center, model_out ha, reduced_self (base_spot ha hp), base_ricci ha hp,
    Rank.pull_zero]

lemma normalized_ricci (ha : |a| < 1) (hp : p ∈ overlap) :
    ricci (model a).1 p = 0 := by
  have i := (model_input ha).sub overlap_sub
  rw [← reduced_self (normalized_spot ha hp.1), ←Proof.natural_red.pair_overlap ha i i hp,
    model_eq_real ha hp.1]

lemma wick_reduced (ha : |a| < 1) (hy : y ∈ wickDom) :
    ReducedRic (model a).2 (model a).2 y = 0 := by
  have i := (model_input ha).sub overlap_sub
  have c : ContinuousOn (ReducedRic (model a).2 (model a).2) wickDom := by
    refine ContinuousOn.congr (f := DeT.red (model a).2 (model a).2 0)
      (fun x hx => ?_) (fun _ hx => reducedRic_eq (wick_spot ha hx) (wick_spot ha hx))
    have m := wick_spot ha hx
    have n := niceM_real.mp (m.reduced.red_nice m (niceV.const 0)).nice
    exact n.self_of_nhds.continuousAt.continuousWithinAt
  exact (Proof.natural_red.pair_linked ha i i).eq_on Linked.zero c continuousOn_const
    (fun _ hp => model_eq_real ha hp.1) hy

lemma wick_ricci (ha : |a| < 1) (hy : y ∈ wickDom) :
    ricci (model a).2 y = 0 := by
  rw [←reduced_self (wick_spot ha hy), wick_reduced ha hy]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

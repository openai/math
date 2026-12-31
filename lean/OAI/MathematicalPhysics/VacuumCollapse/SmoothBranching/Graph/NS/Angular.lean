module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESphereSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Iteration
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TendsCOn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEShift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS.NSProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath

/-!
# Angular dynamics for the ancient graph

Assume C¹ convergence of the angular ODE in deep shifts to a
model, and long-block estimates on the model (north-south dynamics).
We prove block convergence and the angular statistics of the actual
flow, in particular the exceptional-generator dichotomy. See
`Stats` and `stats_of_flow`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

set_option autoImplicit false

open Extensions

open Set _root_.Filter HJ SphereField

lemma tends_flow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℕ → ℝ × E → E} {B : ℝ × E → E} {s t : ℝ} {x : E}
    (hl : (odeC B).Lives s x t)
    (h : ∀ r ∈ uIcc s t, TendsCAt 1 atTop v B (r, (odeC B).flow s x r)) :
    TendsCAt 1 atTop (fun k => (odeC (v k)).flowMap) (odeC B).flowMap (s, x, t) := by
  exact ((odeC_good B).tendsCAt_flowMap (w := v)
    (D' := fun i => {p | ContDiffAt ℝ 1 (v i) p}) hl
    (.of_forall fun _ => odeC_good _) le_rfl (by simp)
    (fun r hr => (h r hr).eventually_contDiffAt le_rfl (by simp)) h).1

variable {n : ℕ} {v B : ℝ × V n → V n} {T : ℝ}
  (hB : Good B 1 univ)
  (htends : ∀ t {x}, rad x = 1 →
    TendsCAt 1 atTop (fun k => shift (seam T k) v) B (t, x))

include hB htends

/-- Joint flow convergence across a shifted window about a seam. -/
public lemma flow_tends (s t : ℝ) {x : V n} (hx : rad x = 1) :
    TendsCAt 1 atTop
      (fun k p => (odeC v).flow (seam T k + p.1) p.2.1 (seam T k + p.2.2))
      (odeC B).flowMap (s, x, t) := by
  have eq : (fun k (p : ℝ × V n × ℝ) =>
      (odeC v).flow (seam T k + p.1) p.2.1 (seam T k + p.2.2)) =
      (fun k => (odeC (shift (seam T k) v)).flowMap) := by
    funext k p
    exact (odeC_flow_shift ..).symm
  rw [eq]
  exact tends_flow (hB.lives trivial trivial hx)
    (fun r _ => htends r (hB.rad_flow trivial trivial hx))

/-- Forward block maps converge in C¹. -/
public lemma block_tends {x : V n} (hx : rad x = 1) :
    TendsCAt 1 atTop
      (fun k x => (odeC v).flow (seam T (k + 1)) x (seam T k))
      (fun x => φ B (T, x)) x := by
  have hc : ContDiffAt ℝ 1 (fun x => ((0 : ℝ), x, T)) x :=
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)
  have ht := (flow_tends hB htends 0 T hx).reindex (tendsto_add_atTop_nat 1)
  have hv := hc.tendsCAt.andThen ht
  simp only [add_zero, seam_succ] at hv
  exact hv

/-- Angular statistics on an ancient null graph. -/
public theorem stats_of_flow {src sink : V n} {r o : ℝ}
    (hm : Model {x | rad x = 1} src sink r (fun x => φ B (T, x)))
    (hT : 0 < T) (hv : Good v 1 (Iio o)) :
    ∃ depth star, Stats {x | rad x = 1} src sink r (fun k x => φ v (seam T k, x)) depth star := by
  have hK := isCompact_rad_eq (n := n) 1
  have ht (k) : seam T k ∈ Iio o := (seam_nonpos hT.le k).trans_lt hv.zero_mem
  have hc : TendsCOn 1 atTop
      (fun k x => (odeC v).flow (seam T (k + 1)) x (seam T k))
      (fun x => φ B (T, x)) {x | rad x = 1} :=
    fun _ => block_tends hB htends
  apply Dichotomy.statistics
  refine hm.transfer hK (fun k => hv.bijOn_flow hv.zero_mem (ht k)) ?_ ?_
    (hc.tendstoUniformlyOn hK) ?_
  · intro k x hx
    apply ContinuousAt.continuousWithinAt
    exact (hv.cd_φ (ht k) hx).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)
  · exact fun k _ hx => hv.flow_φ (ht (k + 1)) (ht k) hx
  · simpa only [one_div_mul_eq_div] using
      hc.eventually_dist_le hK le_rfl (show 0 < (1 : ℝ) / 4 by norm_num)

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.NS

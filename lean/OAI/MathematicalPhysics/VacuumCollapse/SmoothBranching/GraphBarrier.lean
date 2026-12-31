module
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphHorizon

/-!
# Radial graph barriers in the expanding chamber; ruling rigidity

As in the one-way barrier arguments of the manuscript, e.g. to pass
from an auxiliary graph to its pre region, we use positivity of the
radial gap differential on the future cone at the barrier. Off the
barrier, the metric on it still controls the sign up to an error
linear in distance, uniformly for use through resets.

Main hypotheses `Outflow` and `Reg 2` are radial, the former involving
the metric only at gap zeros. In the causality lemmas we additionally
ask that the metric be C¹, Lorentzian and sliced around these zeros;
nothing is needed away from there. All results allow non-open time sets.

The statements are provided via the contract `Graph.BarrierAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

/-- Metric C¹ and staying sliced in neighborhoods of the gap zeros. -/
def RadGraph.RegularNear (h : RadGraph) (g : V 4 → Mat 4 4) (I : Set ℝ) : Prop :=
  ∀ p : V 4, p 0 ∈ I → h.gap p = 0 →
    ContDiffAt ℝ 1 g p ∧ ∀ᶠ q in 𝓝 p, Sliced (g q)

namespace Graph

class BarrierAPI : Prop where
  /-- Strictness on future timelike vectors, by transversality. -/
  time_pos {h : RadGraph} {g : V 4 → Mat 4 4} {I : Set ℝ} (ho : h.Outflow g I)
      (hr : h.Reg 1 I) {p : V 4} (ht : p 0 ∈ I) (hp : h.gap p = 0)
      (hs : Sliced (g p)) {v} (hv : (Cone.ofSlice (g p)).time v) :
    0 < fderiv ℝ h.gap p v

  /-- Uniform infinitesimal bound in a collar, even for metrics varying off the graph. -/
  bound {h : RadGraph} {g : V 4 → Mat 4 4} {I : Set ℝ} (ho : h.Outflow g I)
      (hr : h.Reg 2 I) (hI : IsCompact I)
      (hc : ContinuousOn g {p : V 4 | p 0 ∈ I ∧ h.gap p = 0})
      (hs : ∀ p : V 4, p 0 ∈ I → h.gap p = 0 → Sliced (g p)) (A : ℝ) (hA : 0 ≤ A) :
    ∃ K > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ p : V 4, p 0 ∈ I → |h.gap p| < δ →
      ∀ m, Sliced m → dist m (g (h.proj p)) ≤ A * |h.gap p| →
      ∀ v, (Cone.ofSlice m).causal v →
      -(K * |h.gap p| * v 0) ≤ fderiv ℝ h.gap p v

  /-- Strict pre and closed pre are past sets. -/
  causal_gap {h : RadGraph} {g : V 4 → Mat 4 4} {I : Set ℝ} (ho : h.Outflow g I)
      (hr : h.Reg 2 I) (hg : h.RegularNear g I) {W : Set (V 4)}
      (hw : ∀ p ∈ W, p 0 ∈ I) {p q} (hc : (Lor.ofSlice g).Causal W p q) :
    (h.gap q < 0 → h.gap p < 0) ∧ (h.gap q ≤ 0 → h.gap p ≤ 0)

  /-- Causally related points on the horizon have the same ruling label. -/
  mark_eq {h : Horizon} {g : V 4 → Mat 4 4} {I : Set ℝ} (hn : h.Null g I)
      (hb : h.Basic 2 I) (hg : h.RegularNear g I) {W : Set (V 4)}
      (hw : ∀ p ∈ W, p 0 ∈ I) {p q} (hc : (Lor.ofSlice g).Causal W p q)
      (hp : h.gap p = 0) (hq : h.gap q = 0) :
    h.mark p = h.mark q

namespace Horizon.Null
export BarrierAPI (mark_eq)
end Horizon.Null
end Graph

namespace RadGraph.Outflow
export Graph.BarrierAPI (time_pos bound causal_gap)

variable [Graph.BarrierAPI] {h : RadGraph} {g : V 4 → Mat 4 4} {I : Set ℝ}
  (ho : h.Outflow g I) (hr : h.Reg 2 I) (hg : h.RegularNear g I)
  {W : Set (V 4)} (hw : ∀ p ∈ W, p 0 ∈ I)
  {p q : V 4} (hc : (Lor.ofSlice g).Causal W p q)
include ho hr hg hw hc

lemma causal_neg : h.gap q < 0 → h.gap p < 0 :=
  (ho.causal_gap hr hg hw hc).1

lemma causal_nonpos : h.gap q ≤ 0 → h.gap p ≤ 0 :=
  (ho.causal_gap hr hg hw hc).2

end RadGraph.Outflow

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

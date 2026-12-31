module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipal
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Attraction and gate geometry for the auxiliary expansion problem

`Collects` is for the whole periodic core. In Theorem A it allows
either the source or the sink as future limit. That's appropriate
for the finite-order estimates used on that core: the sink, though
unfavorable at unlimited orders, can have favorable strict decay
at the finite orders of interest.

`GateChoice` is about cutting down further. Here we target just
the neutral ray, and this is important in recovering full
smoothness. In Theorem A, the region *excludes* the sink.

Here `g` denotes a **covariant** metric.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

set_option autoImplicit false

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

/-- Two-sided trapped causal paths are asymptotic forward to one of the given rays. -/
def Collects (g : V 4 → Mat 4 4) (K : Set (V 4))
    (rays : Set ((ℝ → V 4) × ℝ)) : Prop :=
  ∀ p : ℝ → V 4, (Lor.ofSlice g).CausalOn p univ →
    (∀ t, p t 0 = t) → (∀ t, p t ∈ K) →
    ∃ γ χ, (γ, χ) ∈ rays ∧ Tendsto (fun t => dist (p t) (γ t)) atTop (𝓝 0)

/-- A region within the collar of the core suitable for running the gate argument. -/
structure GateChoice (P : ℝ) (g : V 4 → Mat 4 4) (src : ℝ → V 4)
    (K : Set (V 4)) (v b : ℝ) (R : Region) : Prop where
  period : R.period = P
  in_collar : R.K ⊆ Metric.thickening v K
  inflow : ∀ x ∈ R.K, x ∈ R.inflow → rad (sp x) < b
  outflow : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ R.K, x ∉ R.inflow →
    ∀ m, Sliced m → dist m (g x) < ε →
    ∀ z, (Cone.ofSlice m).causal z → fderiv ℝ R.rho x z ≤ 0
  source : ∀ t, src t ∈ R.K
  attracts : Attracts R (fun x => (Cone.ofSlice (g x)).causal) src

/-- Elementary station geometry lemmas used in setting up the auxiliary problem. -/
class CollectionAPI : Prop where
  attractsTo {g : V 4 → Mat 4 4} {R : Region} {rays : Set ((ℝ → V 4) × ℝ)}
      {d : V 4 → ℝ}
      (hc : Collects g R.K rays)
      (hd : ∀ γ χ, (γ, χ) ∈ rays → ∀ x ∈ R.K, |d x| ≤ dist x (γ (x 0))) :
    AttractsTo R (fun x => (Cone.ofSlice (g x)).causal) d

  /-- Realize a periodic closed set by a smooth level set
  (to apply APIs speaking of regions). No outflow properties here. -/
  exists_region {P : ℝ} {K : Set (V 4)} (hP : 0 < P) (hc : IsClosed K)
      (hp : Function.Periodic (fun x => x ∈ K) (tx P 0))
      (hb : ∃ C, ∀ x ∈ K, ‖sp x‖ ≤ C) :
    ∃ R : Region, R.period = P ∧ R.K = K

  /-- Robust transversality at a buffer boundary. -/
  sphere_tolerance {g : V 4 → Mat 4 4} {P r : ℝ}
      (hP : 0 < P) (hp : Function.Periodic g (tx P 0))
      (hc : Continuous g) (hs : ∀ x, Sliced (g x)) (hr : 0 < r)
      (h : ∀ x : V 4, rad (sp x) = r →
        (Cone.ofSlice (g x)).temporal (grad (fun y => rad (sp y)) x)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : V 4, rad (sp x) = r →
      ∀ m, Sliced m → dist m (g x) < ε →
      (Cone.ofSlice m).temporal (grad (fun y => rad (sp y)) x)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

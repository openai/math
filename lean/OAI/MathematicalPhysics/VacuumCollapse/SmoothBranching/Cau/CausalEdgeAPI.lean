module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau.CausalEdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalVariationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs

/-!
# Exclusion results at the conformal boundary

See `Edge.Proof`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau

set_option autoImplicit false

public section

open Set Filter Topology
open scoped ContDiff

class EdgeGeoAPI : Prop where
  /-- A future-directed causal geodesic in the physical region ending
  at null infinity must go to infinite affine parameter and be null. -/
  exclusion {N : Mfd 4} {g h : Lor N} {M : Set N}
    (hg : g.Regular 2 M) (same : g.SameCones h)
    {E : Edge h} (hm : E.Matches g M)
    {q : N} (hq : q ∈ E.chart.source) (hy : E.chart q 1 = 0)
    {p : Tangent N} (hp : p.base ∈ M) (hc : g.IsCausal p)
    (ht : Tendsto (g.pos M p) (upperEnd (g.life M p)) (𝓝 q)) :
    Ici 0 ⊆ g.life M p ∧ g.normSq p = 0

class EdgeTrapAPI : Prop where
  /-- A trapped set cannot admit a "first arrival":
  a future-directed null geodesic from it ending at null infinity,
  such that on a tail each point locally minimizes the optical coordinate
  among points reachable in the physical region from the set. -/
  trap_arrival_false {N : Mfd 4} {g h : Lor N} {M K : Set N} {q : N} {E : Edge h}
      {p : Tangent N} :
    g.Vacuum ∞ M → g.SameCones h → g.OuterTrapSet M K →
    q ∈ E.chart.source → E.chart q 1 = 0 → E.Matches g M →
    p.base ∈ K → p.vec ≠ 0 →
    g.IsCausal p → g.normSq p = 0 → Ici 0 ⊆ g.life M p →
    Tendsto (g.pos M p) atTop (𝓝 q) →
    (∀ᶠ t in atTop, ∀ᶠ z in 𝓝 (g.pos M p t),
      z ∈ g.future M K → E.chart (g.pos M p t) 0 ≤ E.chart z 0) →
    False

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cau

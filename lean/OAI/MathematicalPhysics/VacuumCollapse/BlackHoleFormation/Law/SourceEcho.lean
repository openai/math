module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law.SourceMarket

/-!
# Detailed echo geometry

Beyond transmission and price control, we need some geometry for
excluding weak trapping:

* towards the tip, angular separations can grow only slowly,
  relative to the metric contraction (in the self-similar limit);
* birth at an address where every nearby angular label has a macroscopically
  separated partner that shadows it back to the tip.

This file specifies those properties. Note the order of quantifiers:
shadowing to prescribed angular tolerance ε, with launch separation δ
allowed to depend on ε, but not on how close to birth we are.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

set_option autoImplicit false

@[expose] public section

open SmoothBranching

open Filter Set
open scoped Topology Matrix.Norms.Elementwise
open SmoothBranching.ADS.Star (Core)

/-- Asymptotic discrete self-similarity and bunching, on E. -/
structure Echo (ρ : ℝ) (c : Core) (g : V 4 → Mat 4 4) (h : Graph.Horizon) : Prop
    extends EView ρ c g h.r where
  pos : 0 < ρ
  time : 0 < c.T
  horizon : h.Basic 3 univ
  null : h.Null g univ
  smooth : ContDiff ℝ 3 g
  slice (p : V 4) : Sliced (g p)
  ricci (p : V 4) : h.gap p = 0 → Coord.ricci g p = 0
  scale (p : V 4) : g (p + tx c.T 0) = Real.exp (2 * ρ * c.T) • g p
  height (t : ℝ) (x : V 3) : rad x = 1 → h.r (t + c.T,x) = h.r (t,x)
  shift (t : ℝ) (x : V 3) : rad x = 1 → h.flow (t + c.T,x) = h.flow (t,h.flow (c.T,x))
  lip (x y : V 3) : rad x = 1 → rad y = 1 →
    dist (h.flow (-c.T,x)) (h.flow (-c.T,y)) ≤ Real.exp (ρ * c.T / 2) * dist x y

/-- Partners near birth on the core horizon. -/
def Partners (c : Core) (z : V 3) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > 0, ∀ᶠ x in 𝓝[{x | rad x = 1}] z,
    ∃ y, rad y = 1 ∧ δ < dist y z ∧
      ∀ t ≤ 0, dist (c.h.flow (t,x)) (c.h.flow (t,y)) < ε

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Law

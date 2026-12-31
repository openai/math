module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Chart
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleTarget
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.ReductionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Passage.Escape
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthConePass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthPoleLines
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Cyl.SixthStationGeo

/-!
# Geometry transfer predicate

Input metric pair, close in corrected-ray comparisons in both cylinders
(V D13). Output the full station geometry except for curvature tests.
These notions are tied together by `Bundle.transfer`, a persistence result
along long cycles: any metric pair optically close to the macro cycle
(meaning: `DualCmp` to all its frozen limits) has the desired geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open Cyl

/-- Both single-chart comparisons, and spin comparison near focus. -/
structure DualCmp (g : ℋ Pair) (c : ℋ (Side → Corr)) (t : ℋ ℝ) (g₀ : Pair) : Prop where
  left : WeakCmp (g .inner) (c .inner) t (g₀ .inner) Set.univ
  right : WeakCmp (g .outer) (c .outer) (-t) (g₀ .outer) Set.univ
  spin (N : Orbit) :
    IsOrbit (g₀ .inner) 1 N →
    (∀ a, ‖(N.p a).1 - focus‖ < 0.01) →
    (∀ a, (Ray.dir (N.p a)).2 0 < -0.9) →
    SpinCmp (g .inner) t (g₀ .inner) N

/-- Frozen limit test. -/
structure Twin (w : ℋ Cell) (t : ℋ ℝ) (g₀ : Pair) : Prop where
  good : Good 20 g₀
  left : MetCmp 10 (toPair w.g .inner) t (g₀ .inner)
  right : MetCmp 10 (toPair w.g .outer) (-t) (g₀ .outer)

/-- Prerequisites on the input metric and correction. -/
structure Scene [Cut] (g : Pair) (c : Side → Corr) (L : ℝ) : Prop where
  good : Good (10 * Cut.M) g
  periodic : ∀ s, Periodic (g s) L
  regular : ∀ s, Corr.Regular (10 * Cut.M) (c s)
  corr_periodic : ∀ s, Corr.Periodic (c s) L

/-- Output geometry for an input pair. -/
structure Visit [Cut] [Trial] (g : Pair) (h : Side → Horizon) (m : Mark)
    (u : X 4) (w : Cell) (e : ℝ) : Prop where
  opt : StationOpt Cut.M alpha period g h m
  bi : BiAttractor g h
  cones : CenterCones g h
  escape : Passage.Escape count g h m.ray
  band : |m.v.s - (J + 1/2)| < 0.1
  close : ‖m.v - Cycle.target u‖ < Cycle.delta / 100
  cap : ∃ d > (0:ℝ), ∀ x ∈ tube 1, -d < gap (h .outer) x → pun .outer x ∉ Red.cone e
  bright : ∀ x, gap (h .inner) x = 0 →
    ∃ p ∈ shell 3, bank⁻¹ < Red.bright w (pun .inner x) p

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

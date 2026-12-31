module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Arena
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Twist

/-!
# Exterior over all times

The cap exterior remains regular over the whole time line. We use it
not just for capping but for the completeness part of the past argument
(cf. ADS late exterior and causality / photon arguments).

`World` describes this all-time geometry, in macroscopic Canvas coordinates.
The `World` predicate alone does not specify a boundary marking.
Besides exact regularity for each
individual geometry, we require three asymptotic regimes away from the
photon radius; the comparisons in these regimes are all uniform in time.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Filter Canvas
open scoped ContDiff Real Matrix Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

def outerTube [Request] [Design] [Moment] (δ : ℝ) : Set (V 4) :=
  {p | m * (2 - 2 * δ) ≤ rad (sp p) ∧ rad (sp p) ≤ π / 2}

structure World [Request] [Design] [Scene] (δ : ℝ) (g : Hy (V 4 → Mat 4 4)) : Prop where
  solution : Ev (∀ p ∈ outerTube δ, Solution 1 ∞ g p)

  /-- Around the photon radius, we still have zeroth-order convergence in core units. -/
  ring_limit {p : Hy (V 4)} : Ev (2.6 ≤ rad (sp p) ∧ rad (sp p) ≤ 3.4) →
    ‖corePhysical g p - schw p‖ ≺ 1
  /-- One more derivative stays bounded for each individual geometry (all times);
  not asserting uniformity over the family. -/
  ring_bounded : Ev (∃ B : ℝ, ∀ p : V 4, 2.6 ≤ rad (sp p) → rad (sp p) ≤ 3.4 →
    jnorm 1 (corePhysical g) p ≤ B)

  /-- Core scale, away from the photon radius. -/
  core_limit {p : Hy (V 4)} :
    Ev (2 - 2 * δ ≤ rad (sp p)) → rad (sp p) ≲ 1 → 1 ≲ rad (sp p) - 3 →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (corePhysical g - schw) p

  /-- Intermediate, annular jets of physical metric. -/
  ann_limit {p : Hy (V 4)} : m ≺ rad (sp p) → rad (sp p) ≺ 1 →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (fun q => phys 1 g (win p q) - eta 4) 0

  /-- Macroscopic. -/
  macro_limit {p : Hy (V 4)} : 1 ≲ rad (sp p) → Ev (rad (sp p) ≤ π / 2) →
    ∃ A : Hy ℝ, A ≺ 1 ∧ AllJetAt .base A (g - emptyMetric) p

/-- Contract for the cap exterior. -/
class WorldAPI [Request] [Design] [Scene] [Arenas] : Prop where
  cap : World Arenas.δ arena.cap
  mark : Ev (∃ t : Twist, t.Aligned arena.cap ∧ ∀ p ∈ short, t.map p = p)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align

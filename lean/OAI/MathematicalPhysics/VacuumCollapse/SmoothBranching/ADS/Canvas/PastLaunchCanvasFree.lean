module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvas

/-!
# Wall without temporal slicing

Variant of `Canvas.API.wall_good` leaving the orientation as an input.
We need not know it comes from horizontal spacelike slices throughout
the spacetime region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas

set_option autoImplicit false

public section

open scoped Real ContDiff

class FreeAPI : Prop where
  wall_good {a : ℝ} {k : ℕ∞ω} {g : Lor (flat 4)} {U : Set (V 4)}
    (ha : 0 < a) (hk : 2 ≤ k) (hk' : k ≤ ∞) (ho : Open a U)
    (hr : ∃ O, U ⊆ O ∧ g.Regular k O)
    (hric : ∀ p ∈ U, a * rad (sp p) < π / 2 →
      Coord.ricci (phys a g.mat) p = (-3 * a ^ 2) • phys a g.mat p)
    (hb : ∀ p ∈ U, Boundary a g.mat p)
    (ht : ∀ p ∈ U, a * rad (sp p) = π / 2 → g.time p (tx 1 0)) :
    ({ wall a g.mat with h := g } : Wall (flat 4)).Good k U

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas

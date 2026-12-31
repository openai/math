module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Play
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tail.Approx

/-!
# The focused approximate solution ([V] K1)

Interface shared by `Training`, `Carving`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

set_option autoImplicit false

open Aug Tail
open Source (Config)

variable {c : Config}

/-- Output for use in stabilization and carving. Approximate primal
solution with the estimates, and pinned linear response to *any*
admissible target, up to negligible acceleration error.

Pins: zero through time zero, no variation of rates or profile,
polynomial bounds even through the whole future. -/
structure Output (j : Job c) (K : Scale) (p : ℋ (Play c)) : Prop
    extends Estimates j K p where
  approx : ApproxOK K j.base j.box p
  pins : ∀ r : ℋ Target, Admissible j K r →
    ∃ x : ℋ (Run c ℝ), ApproxLin K p (r.force p) x

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus

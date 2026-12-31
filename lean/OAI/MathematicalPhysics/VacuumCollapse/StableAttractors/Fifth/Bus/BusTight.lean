module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Fit

/-!
# Positive-channel tests on feedback profiles

Tight split convention used for selected paths. A `Tip` is additionally
a unit test: label cap zero, cost zero, central valuation unit.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

open scoped Est

open Ep (K)
variable [Epoch]

abbrev Tight (s : ℋ Socket) (d c : ℝ) (v : ℋ Profile) : Prop :=
  Fit s 0.91 d c v

@[estimate v]
structure Tip (s : ℋ Socket) (v : ℋ Profile) : Prop where
  tight : Tight s 0 0 v
  unit : K.Lo 0 (s.pos v 0)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondVenue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailDeck

/-!
# Fixed configuration for single-packet probes
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

set_option autoImplicit false

/-- For an individual linear probe. We don't require any stability
or eigenvalue assumptions for this. -/
structure Testable {c : Source.Config} (j : Job c) : Prop where
  order : j.order = 1
  count : j.count = 1
  scene : j.Scene
  deck : j.root.Deck j.D
  cover : tsupport j.root.profile ⊆ j.box

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Focus.Job

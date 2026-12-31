module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Device
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Network
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Output after both stabilizations

For an arbitrary network and prescribed width, we can get a forward
station: stable shrinking chamber with that circuit, with an armed
neutral group monitored in the expanding chamber, and rank. This is
the input to the final splitting step.
-/

set_option autoImplicit false
public section
open SmoothBranching
open Stabilization.Branching

open SmoothBranching.Ultra Stabilization.Branching.Ultra Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab

class BuildAPI [SiteCore] [SiteData] [Cusp.Engine] [Tracks] [Stage] : Prop where
  forward (G : Network) (k : ℕ) :
    Ev (∃ (e : Env) (s : Console e.θ) (n : ℕ) (c : East.Config n),
      e.θ = Param.turf ∧ e.circuit = G.circuit ∧ e.rev = false ∧
      e.policy = c.policy e.θ k ∧
      Fitted e true s ∧ Rendered e true s.toShow ∧ s.Stable)

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization

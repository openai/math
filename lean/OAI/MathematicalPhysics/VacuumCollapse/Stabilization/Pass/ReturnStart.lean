module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass.Policy
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.GraphDesign
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskStory
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Firewall
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

open Stabilization

/-!
# Starting the reverse pass

We start with the network on the forward-shrinking side. We can put
a blank cartridge on the other side and make a workstation in reverse.
It remembers the network marks (as well as header and posture requirements)
and has enough rank to adjust them independently.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open Stabilization.Branching

open Stabilization.Branching.Cal SmoothBranching.Stab Stabilization.Branching.Stab

def back [SiteCore] [SiteData] (e : Env) (w : Safety) : Env where
  farm := e.farm
  plan := ⟨emptyCircuit, plainDesign e.θ.Λ e.θ.J⟩
  safety := w
  rev := true
  dim := e.dim
  policy := policy e

open SmoothBranching.Ultra in
class StartAPI [SiteCore] [SiteData] [Stage] : Prop where
  run : Ev (∀ π : Plan, π.design.J = Param.turf.J →
    π.design.Good π.circuit Param.turf.Λ → π.circuit.writes = ∅ →
    ∀ n : ℕ, ∃ (e : Env) (w : Safety),
      e.plan = π ∧ e.θ = Param.turf ∧ e.rev = false ∧ e.dim = n ∧
      Partner e (back e w) ∧ Legit (back e w) ∧ Fireproof (back e w) ∧
      ∃ t, Rendered (back e w) false t)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Pass

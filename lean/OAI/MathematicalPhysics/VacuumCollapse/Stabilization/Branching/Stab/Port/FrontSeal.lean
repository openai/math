module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Day
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Play.Ray.SteerAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

/-!
# Seal for steering

Alongside the forward vacuum identities at a pre-laser scope,
we also obtain constraint vanishing throughout the chamber for
periodic variations as needed for the Jordan argument.
-/

set_option autoImplicit false

@[expose] public section

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

class StrongAPI [Tracks] [Stage] [Cusp.Engine] [Gear.Climate] : Prop where
  strong {e n} {b : Scope e n} (hb : b.OK) : Play.Ray.Strong b.s.toTake

class VacuumAPI [Tracks] [Stage] : Prop where
  ein_zero {e n} {b : Scope e n} (h : b.OK) (x : V 4) (hx : rad (sp x) < 0.12) :
    EAlg.ein 0 (WJ.j2 (Beat.phys b.g) x) = 0

namespace Scope.OK

export VacuumAPI (ein_zero)
export StrongAPI (strong)
end Scope.OK

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Boat.Admit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.PriceTide

/-!
# Permission for screened fillings

Part of the reflecting proof. See ADS `qscreen` and `iprice`.

Here we consider fillings with the pilot (at the small-body screen in
the pump construction) but no probing controls. Even that case needs
an authorization since the pole must be identified well: in particular
we will have robust dominance from the primary cell. Thus we can
authorize the transaction in a broad range, not just at a solution,
suitable for packet vacancies, rotations, etc. Later, using a narrower
range, we will also authorize probing.

Contract for use by the lattice system.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom] [Loft] [OptNorm] [SecNorm] [Tidy]

/-- Ridge criterion for admission without controls. -/
class Marking : Prop where
  plain {v : Boat} {plate ext p} {q : Pilot} :
    v.Port plate ext p → v.Ridge → q.Worthy → v.Admit (.plain q) plate ext p

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr

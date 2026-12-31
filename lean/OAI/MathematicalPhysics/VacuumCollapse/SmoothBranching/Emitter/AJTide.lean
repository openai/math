module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterScreenDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MergerBase

/-!
# Tidal test at a limit station

No forward-contained limiting geodesic has identically zero screen tides.
Interface to continuous tip obstruction (Ih2).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

set_option autoImplicit false
@[expose] public section

/-- Any forward-contained null geodesic encounters a nonzero screen tide. -/
def NoFlatTide (g : MatField) (D : Set (V 3)) : Prop :=
  ∀ z, (∀ t ≥ 0, Slope.Stays g 0 z t D) → Slope.b g 0 z = 0 → ∃ t > 0,
    ¬ Coord.FlatTide g (Slope.pos t (Slope.flow g 0 z t)) (Slope.vec (Slope.flow g 0 z t))

class Tide [BaseStation] : Prop where
  test : NoFlatTide BaseStation.gi World.disk

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Emitter

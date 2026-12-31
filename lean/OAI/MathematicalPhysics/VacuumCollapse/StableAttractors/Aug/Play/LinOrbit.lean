module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Equations

/-!
# Periodic linearized solution
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

set_option autoImplicit false

@[expose] public section

/-- Linearized solution with periodic slots and lab metric, in the
initial-regularity class (as in the stability test). In particular
this includes information about the response to a profile input through
the remainder condition; not just periodicity and the field equations. -/
structure LinOrbit {c : Source.Config} (p : Play c) (u : Feed ℝ) (x : Run c ℝ) : Prop where
  lin : p.Lin Set.univ u x
  data : (p.linSnap u x 0).Has (p.slice 0) (work c)
  slots : Function.Periodic x.slots p.L
  g : Cyl.Periodic x.g p.L

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play

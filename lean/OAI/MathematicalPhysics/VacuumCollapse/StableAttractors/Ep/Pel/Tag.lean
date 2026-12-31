module

/-! # Labels of the two elliptic operators

Factored out so both the implementation of a single shell (Impl.Base)
and the API (Core) can parametrize by this type.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

/-- Pick elliptic division or cutoff; see `Pel.op`. -/
public inductive Pel
  /-- Leading elliptic division. -/
  | W
  /-- Microlocal cutoff. -/
  | S

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

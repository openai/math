module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdFillRegion
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.MacroCoupler
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.AxialWave

/-!
# Installed twin operators
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler

set_option autoImplicit false

@[expose] public section
noncomputable section

variable [Epoch] [Cur] {k : Shape}

/-- Twin on the slow host. -/
def back (C : Coupler k) (R : Region) : Twin k.Idx :=
  Twin.of (k.wave R.frozen R.host) C.host

/-- Actual twin for macro propagation. -/
def op (C : Coupler k) (R : Region) : Twin k.Idx :=
  Twin.of (k.wave R.frozen R.actual) C.actual

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Coupler

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabTurf

/-!
# Core regularity levels

See `Turf` and manuscript Za2, Hc, Hf. Our margins can be large (as fractions
of `S`) in various weak norms. This facilitates, in particular, working with
Eulerian norms instead of Lagrangian registrations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Turf

set_option autoImplicit false

@[expose] public section
noncomputable section

variable (θ : Turf)

/-- Temporal order for trial fields. -/
def xt := θ.S / 100000

/-- First spatial order for trial fields. -/
def xlo := θ.S * 64 / 100

/-- Second spatial order for trial fields. -/
def xhi := θ.S * 68 / 100

/-- Handy reserve (small compared to gaps but much bigger than temporal order). -/
def cash := θ.S / 1000

/-- Solution order including cusp, isotropic. -/
def sound := θ.S * 99 / 100

/-- Slot temporal order. -/
def pitch := θ.sound - θ.cash

/-- High wave order for the remainder after cusp subtraction. -/
def crown := θ.S + 6000 * θ.B

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Turf

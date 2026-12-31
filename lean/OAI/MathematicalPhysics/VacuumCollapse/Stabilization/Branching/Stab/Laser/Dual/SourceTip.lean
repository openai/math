module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.Theater
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual.DualReceipt
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.TakeAPI
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

/-!
# Slot pile

The coefficients of the exact homogeneous slot ODE, including transport
and the dependence of the play on the slot itself, must be known near the
tip through a collection of jets. We record boundedness and nondegeneracy
of the whole data stack as well. The receipt procedure of the dual proof
of Hm3 will use this for the wave and the play.
-/

set_option autoImplicit false

open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Dual

public class PileAPI [Booking] : Prop where
  clear {e : Cal.Env} {N : Theater e} (h : booked N) : Receipt.Clear N.τ.tip

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Dual

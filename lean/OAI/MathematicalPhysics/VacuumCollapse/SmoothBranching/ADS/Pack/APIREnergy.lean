module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.Base

/-!
Compact energy operator in scaled packet variables. Part of the reflecting-wave
packet calculus.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- Scaled compact energy. In a packet chart of time unit u, this corresponds
to u times the compact energy of the installed wave. -/
def rEnergy (u : K) (x : Rad) : Rad :=
  fun z =>
    erg z • x z - (u^2/4) •
      ∑ i : Fin 4, difZ (fun w => difZ x w (Pi.single i 1)) z (Pi.single i 1)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack

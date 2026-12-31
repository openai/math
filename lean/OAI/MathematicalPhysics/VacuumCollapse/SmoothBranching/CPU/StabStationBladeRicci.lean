module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Trial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationVenue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Readings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm

/-!
# Vacuum error for detuned tickets

Hp2.4, equation errors. Contract. Only the I chamber, through radius
.130, only times in a single period. Interpolation leaves a relaxed
exponent more than enough for logic.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

set_option autoImplicit false

@[expose] public section

open Stab Code Param Ultra
open scoped Matrix.Norms.Elementwise

class BladeRicci [Bench] [Venue] [Stock] [Cal.Device] [Cal.Program] [Built] : Prop where
  estimate [Scale] {t : Hy Trial} : Trial.Live t → ∀ p : Hy (V 4),
    Ev (rad (sp p) < 0.130 ∧ p 0 ∈ Set.Ioo 0 cal.P) →
    jnorm (J-2) (Coord.ricci (Hb.physical (Venue.site (factory t.req)).shell.i)) p ≲[sub]
      hh ^ ((400 : ℝ) * A)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU

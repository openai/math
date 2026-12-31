module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.GeoRun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.ChBase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeBuilt

/-!
# Travel: frequency decay

Interface for the frequency estimates of Ch3 on kicked rays.
Here the penalty accounts for potentially long consecutive bridge
runs before seeing the full effect of the exponential frequency drop.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Param

variable [Built]

def penalty : Hy ℝ := circuit.nodes.card + 10

structure Discount [Scale] (s t : Hy ℝ) (f : Hy Track) : Prop where
  slow : f.freq t ≲[Budget.poly YY L] f.freq s
  decay : f.freq t ≲[sub] f.freq s *
    (hh ^ (-penalty) * Real.exp (-(t - s) / (2 * Splan)))
  forward : f.freq t ≲[Budget.level YY] f.freq s * Real.exp ((1.2 / Splan) * (t - s))
  backward : f.freq s ≲[Budget.level YY] f.freq t * Real.exp ((1.2 / Splan) * (t - s))

class TravelAPI [Clock] [Drum] : Prop where
  discount [Scale] {s t : Hy ℝ} {f : Hy Track} :
    Alive s → Travels g₀ s t f → Discount s t f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Geo

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeSensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineTruncModel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Air

/-!
# Station sensor truncation

Reflecting proof; ADS, `imech`, `isynth`. Here is the companion of station
gradient truncation for the radial delay test. For the primary field
read by that delay we use the **same** optical term from the other
sites as enters fine gradient truncation. This allows compensation
later when the exact station equations hold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Wave Screen Wave.Lab

variable [Request] [Design] [Block] [Loom] [OptNorm] [Tidy] [Through]

class MicroTheory : Prop where
  port {v : Boat} {plate : Tray} {p U : ℝ}
      (hp : v.Port plate false p) (h : v.Cabin) (hu : Price U (v.grid.u 0)) :
    Price (U + 0.1 * Vv)
      (v.sensor - air (v.x 0) - (v.optField 1 0).first)
  deck {v : Boat} {plate : Tray} {p U : ℝ} {lam : Dose}
      (hp : v.Deck plate false p) (h : v.Cabin)
      (hl : lam ∈ occPool) (hu : Price U (v.grid.u 0)) :
    Price (U + 0.1 * Vv)
      (v.divSensor lam - air (v.x 0) - (v.optField lam 0).first)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo

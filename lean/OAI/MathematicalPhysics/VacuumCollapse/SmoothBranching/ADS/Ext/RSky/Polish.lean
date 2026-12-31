module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky.Mark
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Plate.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderFront

/-!
# Plate law after high-inclination normalization

What we expose for activation, sweep comparisons, checkpointing.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

noncomputable section

open Silo Stage ZoomCalc

variable [Request] [Design] [Forecast] [Block]

/-- Including the interface conditions for plate handover. -/
structure Passage [Zoom] (a : Hall K) (y z : Slip)
    (through : K → (Fin 4 → K) → K) (P Q : Plate.Suite K) (m : Plate.Fn K) : Prop where
  polished : Plate.Polished a y z P Q
  sky : Plate.SkyTag a z (Q 0) m
  paid (v) : Plate.Paid (y.f * y.page.v 234.73) ((Q v).H - (P v).H)
  target (v x) : a.Scan y.X 0.02 x → through v x ≤ 0.96 →
    ∀ ξ, ξ ⬝ᵥ ξ = 1 → (Q v).target (x,ξ) = (P v).target (x,ξ)
  exactH (v) : ∀ z ∈ Plate.slit, through v z.1 ≤ 0.96 → (Q v).H z = (P v).H z
  radial (v) : ∀ z ∈ Plate.slit, (Q v).H z ≠ (P v).H z →
    0.09 ≤ a.R z.1 ∧ a.R z.1 ≤ 0.241
  disk : a.lane ≠ .main → Q = P

variable [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables] [Lamp]
  [D.Geo.Widget] [Relay.Loom] [Script] [Cast] [NomNow]

class Polish [MixPlate] [PassPlate] [Mark] : Prop where
  passage [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    letI := Scenario.calendar
    Passage Scenario.hall (Calendar.slip 0) (Calendar.slip 1)
      (current.through 31) MixPlate.p PassPlate.p Mark.sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSky

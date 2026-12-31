module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsPrint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo.ScallopsCrest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Slip.DGeoMeasure
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DClipBreeze

/-!
# Footprints for a bank of annual geometry

Supplies actor footprint laws and coverage badges (ADS `dann`)
for D ordinary actuators of a year, assuming layout and the
recipe for their raw footprint scores. Applies also after
changing observer.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc

namespace Vintage

variable [Request] [Design] [Forecast] [Widget] [Zoom] (v : Vintage)

/-- A bank of calibrated staves, with the recipe for the flags. -/
structure Bank extends Wiring v where
  printed : Scallop.Printed v.ann v.dial (apGap v.ann)
    (fun k hull => if hull then (comb k).hull v.ann else (comb k).gap)
    (Widget.flags v.hallRaw v.yearRaw)

/-- D footprint scores. -/
abbrev sound := v.flags.sound

/-- Allow spacetime shifts when using these wings. -/
def Eligible (crop : Bool) (a : Year.Cell) (e : Bool) (w : Wing K) : Prop :=
  ∃ t z, w = Breeze.wing (.az t z) ((v.stave crop a).wing e)

theorem eligible (crop : Bool) (a : Year.Cell) (e : Bool) :
    Eligible v crop a e ((v.stave crop a).wing e) :=
  ⟨0,0, by rw [Rotate.Iso.az_zero, Breeze.wing_ident]⟩

/-- D footprint geometry. -/
structure Swash : Prop where
  renders : v.flags.Renders (Widget.flags v.hallRaw v.yearRaw)
  foam : Foam v.ann v.dial v.sound
  rich : RichFoam v.ann v.dial v.sound
  blur : Blur v.ann v.slip v.sound
  tide {crop a e w} : a ∈ v.cells → v.Eligible crop a e w →
    Tide v.ann v.dial v.sound (row a) crop w
  strong {crop a e w X X'} : a ∈ v.cells → v.Eligible crop a e w → Swoop w X X' →
    Price (2 * v.slip.dialPrices.Δ) (X' - X)
  crest : Crest v.ann v.slip v.sound v.cells (v.Eligible false)

end Vintage

/-- Validity of the footprints at each year, given the recipe and wiring. -/
class Scallops : Prop where
  swash : ∀ [Request] [Design] [Forecast] [Widget] [Zoom] {v : Vintage},
    v.Bank → v.Swash

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Geo

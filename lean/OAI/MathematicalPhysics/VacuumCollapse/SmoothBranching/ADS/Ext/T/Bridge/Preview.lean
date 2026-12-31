module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RRoomStationLow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Harbor.Morn.Halo

/-!
# Toward the exterior pilot

The early solution before opening, recovered from ground sources.
Estimates on a wide belt, including the logarithm for the photon
band.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo Room.Station Harbor

variable [Request] [Design] [Forecast] [Block] [Ell.KRespond]
  [Backdrop] [Vista]

abbrev preview : Pot :=
  dawnGroundK.kcr 0 dawnGroundK.S

class Preview : Prop where
  light : Ell.Light (s 579.75) dawnGroundK.h dawnGroundK.a 0 dawnGroundK.S dawnGroundK.H
  belt : Belt (wide 4.5) preview
  halo : G.Aurora.Log (chart AxK.polar preview)
  venue {x} : |AxK.srad x - 3| ≤ 0.45 → preview x = dawnVenueK x
  close {x} : x ∈ Ell.kBelt → Price (2 * hVal) (preview x - kerr x)
  far {x} : AxK.srad x ∈ Set.Icc 3.19 4.7 → Hol preview (disc 0 x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Bridge

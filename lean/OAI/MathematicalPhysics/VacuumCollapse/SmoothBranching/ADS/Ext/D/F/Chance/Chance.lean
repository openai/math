module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Emission panorama

Parameters common to the fan, outputs of the fan,
and emission stations. ADS d-iteration at one year,
in `K`. Note that we are using next year's chambers.

The floor functions are used in handling angularly-localized loads.
Outside the aperture on which the A load is absent, low waves need not
have radial wavelength bigger than the local depth (floored at lip scale)
even in a window below a fixed depth: one does not want to propagate such
waves to bigger depths. As one enters the aperture one can smoothly lift
this floor; radial solution for the new soft waves can proceed in the
direction of decreasing depth with controlled widths throughout. We taper
only in the angle; the cost is also small for **mixed** probes.

The G integer sets the arithmetic scale in the collision/clearance
calculations for both the fan and emission.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra ZoomCalc T.Glide

variable [Request] [Design] [Forecast] [Zoom]

/-- Parameters common to both parts of the emission construction. -/
structure Chance where
  y : Slip
  b : Ann K
  mz : K
  G : K
  /-- Aperture mask used in defining radial floors. Input pocket angle Y. -/
  net : K → K

namespace Chance

variable (c : Chance)

abbrev d : Dial K := c.y.nextDial
abbrev m : Menu := c.y.page
abbrev f : ℝ := c.y.f
abbrev ω : ℝ := c.f * dgamma c.m
abbrev db : ℝ := c.f * Ext.db c.m
abbrev η : ℝ := c.ω * 1e-25
abbrev zeta : ℝ := c.f / c.m.v 240

/-- Tapered floor of radial width. Between a lip multiple and `U`. -/
def floor (U Y : K) : K :=
  let a := 1e4 * c.d.a
  a * ((U / a).log * c.net Y).exp

abbrev boxEnd : K := mon (c.ω * 0.270)
abbrev fanFloor (Y : K) : K := c.floor c.d.Ldiam Y
abbrev emitFloor (Y : K) : K := c.floor c.boxEnd Y

end Chance

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

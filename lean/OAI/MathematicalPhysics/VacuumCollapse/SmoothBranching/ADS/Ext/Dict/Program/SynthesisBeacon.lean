module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotSpot

/-!
# Badge calibration constants

Used in aperture averaging. The seed cutoff factors into

* the envelope on the slope lane,
* one fleck per finer aperture.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program

set_option autoImplicit false

@[expose] public section
noncomputable section

open SlotAperture ZoomCalc
variable [Zoom]

def envelope (x : K) := cap 1.5 1.9 x

def fleck (x : K) := trust x * cap 0.10 0.20 (trim x)

/-- Four nested periodic factors. -/
def fleckMass (n : ℕ) : K := (∫ᶻ x, (fleck x) ^ n ∂unitZ) ^ 4

/-- Calibration constant for the squared badge cutoff. -/
def beacon : K := fleckMass 2 * ∫ᶻ x, (envelope x) ^ 2

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program

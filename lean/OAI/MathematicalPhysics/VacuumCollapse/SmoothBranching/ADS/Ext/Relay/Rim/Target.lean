module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim.Course
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloCounterLeaflet

/-!
# Eastern cap corners for targeting from the arch

We give these without depending on any stave assembly.
See `Stone.tip` for the course prescription.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design]

/-- The cap parameters, read off the hall. -/
def stone {A : Type} [Field A] [Block] (a : Hall A) : Stone A where
  b := a.ann
  L := a.d ^ s 610
  yaw := a.d ^ s 605
  H := (a.d ^ s 606)⁻¹

variable [Forecast] [Block]

/-- Raw corner target. Coordinates (v,z); `true` for larger z. -/
def target (c : Card ℝ) (b : Bool) : ℝ × ℝ :=
  (stone c.hall).tip (raw (c.year.leaflet.tau ⟨3, ⟨0,c_pos (by decide)⟩⟩)) .east b

/-- Target in a zoom. -/
def anchor [Zoom] (c : Card K) (b : Bool) : K × K :=
  (stone c.hall).tip pen .east b

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Rim

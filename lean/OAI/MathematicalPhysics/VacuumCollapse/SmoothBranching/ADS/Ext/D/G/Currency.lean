module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Maker
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoDial

/-!
# Using the transition waves

Low vocabulary for the extra packet in the exterior iteration.
This packet covers a transition into the annular region. Though
made for use in the ordinary solves of a given era, its geometry is
that of the incoming annulus in the next era. The packet is at a
depth scale intermediate between two years of ordinary construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [Zoom]

/-- Arguments for constructing this packet. Includes sequences of
real inputs to enable recipes with discretionary choices (e.g., rounding
to a period lattice). -/
structure Issue where
  y : Slip
  h : Hall K
  h₀ : Hy (Hall ℝ)
  y₀ : Hy (Almanac ℝ)

namespace Issue
variable (i : Issue)

abbrev menu := i.y.page
abbrev ann := i.h.ann
abbrev d := i.y.nextDial

abbrev make [E.Size] [Maker] :=
  Maker.make i.menu i.h₀ i.y₀ i.h i.y.toAlmanac

end Issue

/-- The area set aside for the waves' geometry. -/
def area (h : Hall K) (y : Slip) : Set K4 :=
  {x | y.nextDial.Admit h.ann 810 x ∧
    ∀ e : ℝ, 0 < e → |h.level x| ≤ (4 + K.real e) * y.nextDial.W}

/-- Depth range for recovery. Like area we allow a halo, to make
width conditions easier. -/
def cold (h : Hall K) (y : Slip) : Set K4 :=
  {x | ∀ e : ℝ, 0 < e → (1e-7 - K.real e) * y.nextDial.W ≤ h.level x}

abbrev Issue.area (i : Issue) := G.area i.h i.y
abbrev Issue.cold (i : Issue) := G.cold i.h i.y

/-- One of the assumptions on the input metric.
Only on this area need we be very close to the nominal annular metric. -/
def Warm (h : Hall K) (y : Slip) (g : MF) : Prop :=
  ∀ x ∈ area h y, Price y.f (g x - (h.ann.gCart x).map fun t => (t : KC))

abbrev Issue.warm (i : Issue) := Warm i.h i.y

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

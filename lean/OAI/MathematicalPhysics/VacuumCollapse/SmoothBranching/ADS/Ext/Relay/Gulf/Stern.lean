module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf.Pier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Face

/-!
# Motion data for short-chord footprint protection

Some local data for movements of the cap and arc packets. Plus
notation for being over an acquisition threshold at the lip.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo D.Geo DSL

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- Pull toward shallow depths at end of a run.
(Note the strength required is very small.) -/
def Pull (t : Brochure) (x x' : K4) : Prop :=
  t.hall.level x ≤ 2 * collar t →
    ∃ Y Y', Sight t.hall.ann x Y ∧ Sight t.hall.ann x' Y' ∧
      t.hall.level x' + collar t * |Y' - Y| ≤ t.hall.level x

def shoulder (t : Brochure) : Set K :=
  Set.Icc (0.99 * t.slip.dial.Hdiam) (1.02 * t.slip.dial.Hdiam)

open Fly

/-- Approximate true position by a stationary view. -/
structure Slipway (t : Brochure) (x : K4) (u : View) : Prop where
  good : u.Good t.hall
  depth : |t.hall.level x - u.x| ≤ 0.001 * t.hall.level x
  close : u.x ≤ 3 * t.slip.dial.Hdiam → Price (t.slip.x * c 180) (x - u.cart t.hall.ann)

def Coast (t : Brochure) (x x' : K4) : Prop :=
  ∃ u u', Slipway t x u ∧ Slipway t x' u' ∧
    u.leg = u'.leg ∧ u.x = u'.x ∧ u.Y ∈ u'.aft t.hall

def lip (a : ℝ) : K := (1 + K.real a / 1000) / 20

def over (t : Brochure) (a : ℝ) (x : K4) : Prop :=
  Lap t.slip.dial.lipDiam (lip a * t.slip.dial.lipDiam) (t.hall.level x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Gulf

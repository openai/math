module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Office
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Wax
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Issue.Concert
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.ShellStage

/-!
# Geometry of the transition packet

For using it amidst the ordinary packets, as a guest, we're especially
concerned with its chord geometry: the rulings which will participate
in a DSL movement system, and also the raw passes available for each
of the pump channels on those rulings. The `Office` data stand for the
panoply of information about a packet; here we record how its geometry
is the concrete geometry obtained from an annulus and year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Lyre Head

variable [Request] [Design] [Forecast]

namespace Issue
variable [Zoom] (i : Issue)

/-- Charge for the geometry. -/
abbrev priceTag := i.y.f * (db i.menu * 10 ^ 6)

/-- We use just the long band in the ordinary solves. -/
abbrev east (e : Seat) : Hue i.menu := toLex ((0 : Band i.menu), e)

variable [Flute]

def chord (e : Seat) : DSL.Ruling :=
  let w := i.roll.wing (i.east e)
  ⟨w.chart, w.warp⟩

def ride (x y : K4) : Prop :=
  ∃ e l s t, let w := i.roll.wing (i.east e)
             x = w.chart.pos (l,s) ∧ y = w.chart.pos (l,t) ∧
               x ∈ i.base.shutter ∧ Attached w (l,s) ∧ w.Pass l s t

def look (x : K4) (c : K) : Set K4 := {v | i.roll.Incoming i.y.f x c v}

end Issue

variable [E.Size] [Maker] [Office] [Flute]

/-- Geometric identifications. -/
class Company : Prop where
  single [Zoom] {i : Issue} : i.Credible → Office.single i 0 0 = i.make
  geo [Zoom] (i : Issue) : Office.geo i = i.chord
  move [Zoom] (i : Issue) : Office.move i = i.ride
  eye [Zoom] (i : Issue) : Office.eye i = i.look

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

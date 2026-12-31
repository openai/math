module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Screen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnArcherAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Card
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Fuse.Whoso
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.KilnCollierAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.MusterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Grain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Dawn
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Vega
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.DewAPI

/-!
# Transaction law of the Kiln

Assembly interface for F.D5–10 on an honest office of the Engine.
Used in inspecting each reserve, the pilot shot, installing a
reserve, and subsequent restorations.

* `span` — pressure calculus (support, projections, costing).
* `stock` — wage occurrence, high passes, stamps.
* `hours` — economy of bids and bills.
* `coal` — hollow-tag annihilation.
* `muster` — atom-by-atom cohort expansion.
* `grain` — the packet tests behind a single-chip charge.
* `dawn` — calculating a cohort charge by reducing to single chips.
* `vega` — pieces for the mixed optical coefficient.
* `dew` — clearing stars in cutting.

See also `Kiln.Archery` for the first variations themselves.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

open ZoomCalc Place Aurora Kiln

class KilnLaw [Request] [Design] [Forecast] [Size] [Socket] [Charter] : Prop where
  span [Zoom] {i z o} : Office.Honest i z o → Span o
  stock [Zoom] {i z o} : Office.Honest i z o → Kiln.Fuse.Stock o
  hours [Zoom] {i z o} : Office.Honest i z o → Hours o
  coal [Zoom] {i z o} : Office.Honest i z o → Coal o
  muster [Zoom] {i z o} : Office.Honest i z o → Muster o Show.Valid
  grain [Zoom] {i z o} : Office.Honest i z o → Ore.Grain o Show.Valid
  dawn [Zoom] {i z o} : Office.Honest i z o → Kiln.Dawn o
  vega [Zoom] {i z o} : Office.Honest i z o →
    ∀ m : Ore.Moon o, m.Right → Ore.Vega o m.e m.sample m.key
  dew [Zoom] {i z o} : Office.Honest i z o → Dew o

namespace Office.Honest
export KilnLaw (span stock hours coal muster grain dawn vega dew)

end Office.Honest

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

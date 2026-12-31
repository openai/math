module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.View
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Fences
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope.Separate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.BinderBook

/-!
# Annular coverage on the actual tickets

Compact exterior iteration, a single step. At both the current year
and the year ahead, the full ticket survey has `View` eligibility.
For usage see:

* `Profile` and `Fences`: central movements
* `Swoop`: conversion to pen moves
* `Wide`: width of the zones
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc Silo Stage

variable [Request] [Design] [Forecast] [Block]
  [Relay.Press] [Relay.Loom] [T.Disk.Engine] [Geo.Widget]
  [Aperture] [Vista] [Bell] [T.Glide.Early] [AlmanacTables]
  [Script] [RSky.Lamp] [Cast]

/-- Full ticket survey of the current year. -/
class Now [NomNow] : Prop where
  view [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : View Silo.current

/-- Full ticket survey of the year ahead. -/
class Ahead [NomNext] : Prop where
  view [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : View Silo.ahead

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.Scope

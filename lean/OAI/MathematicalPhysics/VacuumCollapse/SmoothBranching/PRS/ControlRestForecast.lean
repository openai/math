module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Gate.Ability
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Job.StageValid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Control.Forward.Basket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.ControlForwardRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.RouteBeaconReply

/-!
# WKB output for the radiation construction

Predicted metrics on vertices and connectors in PRS III–IV.
The metric need only allow control and pin replies after (separate)
negligible adjustments. Likewise its focusing description may be
given for a negligibly nearby metric.

This interface permits the final solution step (linear estimates
and exact vacuum correction) to be built without the internals of
the laser games.

For the proof of the API, see `Gallery`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

set_option autoImplicit false

@[expose] public section

open Cyl Ultra Control

/-- Approximate metric with profile bounds and control responses. -/
structure Forecast (w : Theater) (d : Hy Games.Gain) (G : Hy Fabric) : Prop where
  gust : w.desk.Gust G w.radius
  dew : w.desk.Dew G
  vac : CdNegl w.site.K (Render.grav G)
  basket : Forward.Basket w G
  reply (j : Job) : j.Valid w d → j.Dealt w G

namespace Control.Gate

/-- WKB construction with a uniform selection for vertices.
Also grants connector families in inheriting theaters;
see `Printed`. -/
class API : Prop where
  ability : Ability Forecast

end Control.Gate

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS

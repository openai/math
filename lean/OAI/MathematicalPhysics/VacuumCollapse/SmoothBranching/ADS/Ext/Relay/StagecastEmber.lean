module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastWardrobeAPI

/-!
# Putting a valid pen or pen pair through the sky

Use the ignition/pose machinery (below, `Dressed` and `Spark`)
in calls to the relay. `booth` includes the frame changes.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]

abbrev Take.booth [Zoom] (a : Take) (t : Toll) := (a.costume t).sky

class Ember : Prop where
  paid [AlmanacTables] [Zoom] [Desk] [Calendar]
      {p : Province} {s : Stagebill} {a : Take} {t} :
    p.OK → s.OK p → a.Pays s t → (a.costume t).Paid
  dressed [AlmanacTables] [Zoom] [Desk] [Calendar]
      {p : Province} {s : Stagebill} {a : Take} {t} :
    p.OK → s.OK p → a.Pays s t → (a.costume t).Dressed a.band
  paired [AlmanacTables] [Zoom] [Desk] [Calendar]
      {p : Province} {s s' : Stagebill} {a b : Take} {t} {i B} :
    p.OK → s.OK p → s'.OK p → a.Pays s t → b.Pays s' t →
    Pledge (a.costume t) (b.costume t) i B →
    Spark.Paired (a.booth t) (b.booth t) i (B.pull (fun v => v 2))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

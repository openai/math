module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.PoleGuarantee

/-!
# Wall overlap contracts

* `Voices`: wall contributions to `Era`, including wall-vs-bridge.
* `Pitch`: the pitch-test and locality parts of `TrenchDeed`,
  preparing for wall-vs-pole.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

set_option autoImplicit false

@[expose] public section

open Stage Silo ZoomCalc

variable [Request] [Design] [Forecast] [Block] [PiecerAll]
variable [Aperture] [Vista] [Bell] [Rider]

class Voices : Prop where
  years [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.wall.Years
  duets [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.wall.Duets
  bridge [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .wall .bridge
  mate [AlmanacTables] [Zoom] [Desk] [Calendar] : Role.Mixed .wall .mate

variable [Grain] [Pole.Intake]

class Pitch : Prop where
  sounds [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill} :
    p.OK → s.OK p → Pole.HarborSounds s.b
  recover [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s t : Stagebill} :
    p.OK → s.OK p → t.OK p → s.b.toTicket = t.b.toTicket →
      ∀ v w, Pole.Local s.b t.b v w

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall

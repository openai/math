module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Fan.Flame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Docket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Sun
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.GliderGem

/-!
# Optics at emission: interface

The station has been laid out with circuits and gliders and a probe law.
The equation solver has returned a new wind earning on its surrogate.
We will extend control to the associated optical plate.

From the previous passage through this region we have an entering
plate. We ask for the material information on it; this requires
retention from the old passage of some refined control, not just the
final plate itself.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [J.Anchor.Oracle] [J.Trainer.Lease]
variable [Plate.Rules] [J.Ray.Rule]

local notation "r" => Clip.purse

class Sun : Prop where
  earn [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand]
      {v C p S} {u} {f w}
      (material : Incoming r J.Trainer.Lease.now v C)
      (veil : Veil r C p S)
      (entry : (r).Storm (inlet r) 0.65 30 .entered (v 0))
      (lee : (r).Lee (inlet r) 0.65 ((r).width 75) (v 0) p)
      (axis : (r).Axis (r).wall p)
      (risen : Fan.Risen house v C u)
      (compat : Wave.Compatible house u f)
      (gem : Glider.Gem f)
      (zenith : Wave.Zenith house f w)
      (rear : ∀ θ a, (r).SameOn (w θ) u.wind a
        {X | 2 * house.c.emit.width ≤ (r).h.level X}) :
    ∃ q, (r).Lee house.goal 0.47 ((r).width 76) (w 0) q ∧
      (r).Calm (J.Ride.bay r) q ∧
      (r).Dent Plate.Rules.island Plate.day1 (r).wall (J.Ride.bay r) p q

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

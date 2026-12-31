module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Sun.Interval
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Wave.Salute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Solve.Finisher

/-!
# Emitting

This packages the final splitting, emission wave sweep with its
steering, cash-in at target earnings, and optical upgrade. One
birth. See ADS demit.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false

open ZoomCalc T.Glide

variable [Request] [Design] [Forecast]

/-- No changes well outside the work area. -/
private theorem rear [Zoom] {b : Pict.House} {v C u f w}
    (l : b.Lawful) (r : Fan.Risen b v C u) (d : Wave.Daybreak b u f w)
    (X) (out : b.h.level X ∉ Set.Icc (-0.5*b.z.dial.Ldiam) (0.05*b.z.dial.Ldiam)) :
    (w 0).g 0 X = (v 0).g 0 X := by
  have pos : 0 < b.z.dial.Ldiam := by rw [l.dial]; exact b.c.L_pos
  have narrow : b.c.emit.width ≤ 1e-10*b.z.dial.Ldiam := by
    rw [l.dial]
    exact b.c.emit.width_le
  have far : 2e-10*b.z.dial.Ldiam ≤ b.h.level X ∨ b.h.level X ≤ -0.5*b.z.dial.Ldiam := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at out
    exact out.symm.imp (fun h => by linarith only [h, pos]) le_of_lt
  have back : X ∈ Wave.rear b :=
    far.imp_left fun h => by linarith only [h, narrow]
  have e := (d.rear 0 0).1 back
  rw [Wind.metric_zero, Wind.metric_zero] at e
  exact e.trans (r.rear 0 X far)

open Stage Silo J.Trainer

variable [Block]
variable [Relay.Press] [T.Disk.Engine] [Aperture] [Vista] [Bell] [AlmanacTables]
variable [Geo.Widget] [Relay.Head] [RSky.Lamp] [Pen.Press] [Pen.Chief]
variable [Script] [Cast] [NomNext] [J.Anchor.Oracle] [Lease]

private theorem prepare [Docket] [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Glider.Prepared house.c where
  placed := ⟨_, Docket.placed⟩
  healthy hx := Docket.healthy (by
    rw [Docket.lawful.dial]
    exact hx.trans (by linarith only [house.c.L_pos]))

public theorem ignite [Plate.Rules] [J.Ray.Rule] [Docket] [Fan.Spark] [Wave.Salute]
    [∀ [Zoom], Solve.Finisher] [Sun] : Fire where
  emit := by
    intro _ _ _ _ _ v p _ payload storms lee axis
    obtain ⟨C, material, _, veil⟩ := payload
    have l := Docket.lawful
    have coat : Fan.Coat house v C :=
      ⟨Pict.House.entry_fan (b := house) l 0 storms material.blank material.width,
        material.close, material.clear, material.coat⟩
    obtain ⟨u, risen⟩ := Fan.Spark.split l coat
    have equipped : Wave.Equipped house u :=
      ⟨⟨l, Docket.lamPocket_price, risen.toGood, risen.toStorm⟩,
       -- Use the explicit predicate lest conversion compare rosters.
       Set.Subset.refl {f | Clip.Hears house.h.ann house.z
         (1000 * (Clip.toll house.z).charge) f}⟩
    obtain ⟨L, lic, grant⟩ := Wave.Salute.begin equipped
    obtain ⟨_, _, _, gem, won, compat, ok, _, fund, earn⟩ :=
      Solve.Finisher.solve L lic prepare
    obtain ⟨w, day, passage⟩ := grant.issue compat won ok fund earn
    obtain ⟨q, lee', calm, dent⟩ := Sun.earn material veil (storms 0) lee axis risen compat gem
      day.toZenith (fun θ a =>
        ⟨fun _ h => (day.rear θ a).1 (.inl h), fun i _ h => (day.rear θ a).2 i (.inl h)⟩)
    exact ⟨w 0, q, ⟨day.exit 0, (passage 0).voucher, (passage 0).anchor, lee', dent.axis, calm⟩,
      dent, rear (b := house) l risen day⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.ignite

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

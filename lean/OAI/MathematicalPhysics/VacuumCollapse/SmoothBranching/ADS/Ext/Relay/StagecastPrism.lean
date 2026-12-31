module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.VenueLane

/-!
# Sharp lane wall vs pole obligation

For this pair we do not require arbitrary-probe sparkles
in `Era`. Instead we specify precisely the lane probe case
needed for `Climate`, where both layers were chosen in a
paid lane and the pose is in the lane probe family.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Stage Silo

variable [Request] [Design] [Forecast] [Block] [Aperture] [Vista] [Bell] [Rider] [PiecerAll]
variable [Grain] [Peaks] [Loom] [Facia] [Keel]

class Prism : Prop where
  sparkle [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {g : Ensemble} :
    p.OK → g.OK p →
      ∀ ⦃d a d' b⦄, Versus g d a d' b → EitherRole a.role b.role .wall .pole →
      ∀ ⦃t : Toll⦄, t.cap = 0 → a.At (g.day d) t → b.At (g.day d') t →
      ∀ (j : VenueLane) (z), j.paid g.coupon Calendar.slow z →
        j.chooses a.role.rank → j.chooses b.role.rank →
        a.crop = j.crop → b.crop = j.crop → j.cost g.coupon ≤ 1000 * t.charge →
        ∀ u ∈ j.probes g.coupon Calendar.slow z, ∀ i,
          let c := (a.costume t).pull (fun s => (u s).1)
          let f := (b.costume t).pull (fun s => (u s).1)
          Spark.Synced 0 c f i .clear (fun s => (u s).2) (glaze c) (glaze f)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Shaft
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Geod.Lens

/-!
# Sharp estimates in the spindle

A companion to `Glide.Shaft`. In addition to tracking readings sharply,
we can get arc statements along these pencils (slices through a
stationary region). We'll do so here at the level of protocol inputs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

open Ultra ZoomCalc DSL Geod Stage Silo Stave Strip T.Glide
open ZoomCalc.Cart (size)

variable [Request] [Design] [Forecast] [Block] [Spindle]
variable [T.Ridge] [Loop] [Cap] [FlightTheory]
variable [Aperture] [Vista] [Bell] [Rider]

/-- Protocol for sharp arcs. -/
class Running : Prop where
  protocol [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {s : Stagebill}
    {a : Take} :
    p.OK → s.OK p → Loaded a s → ∀ {t}, Roomy t s.i a.b.slip s.w a.crop Role.fly.rank →
      ∀ {e : Bool} {v : K → K} {z : Spark.Label} {c},
        (let d := 40 * a.b.slip.dialPrices.Δ
         let l u := level a.b.hall.ann (z u).1
         Spark.Soft d z → Spark.Soft d (fun u => l u / l 0) →
         (∀ u ∈ delta, ∀ x, |a.b.hall.level x| ≤ 1.1 * l u →
           a.b.nom (v u) x = a.b.hall.ann.gCart x) →
         (∀ u ∈ delta, Engaged a (z u) c) →
         Protocol (spindleGear a t) (fun u => (spindleBare a e (v u)).shot) z)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly

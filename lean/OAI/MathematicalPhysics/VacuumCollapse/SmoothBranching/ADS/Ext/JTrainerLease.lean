module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Anchor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.JTrainerHours
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloAir

/-!
# Leasing the active continuation at a generation boundary

In ADS (compact iteration and junction anchor), it is important to
prepare for the next stage's anchor already at the current one.

We keep a real token for this stationary metric (as in `Bus`).
We need it on a whole germ across the junction, in two capacities:

1. Mint the token at the expense of the corresponding stage; when
   doing that stage we can count on a whole neutral configuration
   (`Ready`) and high agreement of its Active with the token.
2. When using an incoming token for next year's anchor, be able
   to restore exact vacuum near it.

`Lease` has the data both ways. The token field is `Bus.ga`. In the
incoming use it might not model an exact stationary vacuum metric,
hence the price comparison (instead of exact modeling) there.

`Exhibits` is an input from annulus work.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open Ultra ZoomCalc Stage Silo Stage.Scenario

def Bus.ga (b : Bus) : Cloth ℝ := b.get 410000

namespace J.Trainer
open Anchor
open Calendar (slip)

variable [Request] [Design] [Forecast] [Block]
variable [Bell] [AlmanacTables] [Aperture] [Vista] [Oracle] [Script]

attribute [local instance] Scenario.calendar

class Exhibits : Prop where
  axle [Zoom] [Desk] [Desk.Compact] [Scenario] (i : ℤ) (hi : 0 ≤ i) :
    (slip i).Axle hall.mz
  vac [Zoom] [Desk] [Desk.Compact] [Scenario] (x : KV 4) :
    ann.Quiet (ann.pitch x) → EE.Spot.ricci ann.gCart x = hall.lam • ann.gCart x
  startup [Zoom] [Desk] [Desk.Compact] [Scenario] :
    (slip 0).age = 0 →
      Startup (slip 0).year.junction ((slip 0).junction hall.mz) ann (spot 0).pJ hall.lam venue

variable [Cast]

class Lease where
  now [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Cloth K
  incoming [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] : Cloth K
  now_charged [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Charged (slip 0).year.junction ann hall.lam now
  incoming_charged [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Charged (slip 1).year.junction ann hall.lam incoming
  ready [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Ready (slip 0).year.junction ((slip 0).junction hall.mz) ann.toSpine (spot 0).pJ hall.lam now
  dawn [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    let p := (slip 0).year.junction
    (slip 0).age = 0 → Close (reach ann (outWidth p)) (p.fy (p.v 234.25)) now venue
  now_raw [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    let p := (slip 0).year.junction
    ∀ x ∈ reach ann (outWidth p), ∀ {X : Hy (V 4)}, Reads x X → Reads (now x) (Cast.token.ga X)
  incoming_raw [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    let p := (slip 1).year.junction
    ∀ x ∈ reach ann (outWidth p), ∀ {X : Hy (V 4)}, Reads x X →
      ∃ v, Reads v (Hand.incoming.ga X) ∧ Price (p.fy (p.v 234.25)) (incoming x - v)
  now_still [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Ev (∀ x, Ax.StationaryAt Cast.token.ga x)
  incoming_still [Zoom] [Desk] [Desk.Compact] [Scenario] [Hand] :
    Ev (∀ x, Ax.StationaryAt Hand.incoming.ga x)

end J.Trainer

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

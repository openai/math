module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastEvent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cinema

/-!
# Speed and heading checks on the gliding congruences

The nominal rays normalized at unit launch. We record, among other
things, a signed estimate on angular momentum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Geod DSL T.Glide Silo
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Request] [Design] [Forecast] [Block]
variable [T.Ridge] [Loop] [Cap] [FlightTheory]

section
variable [Zoom]

/-- At phase point `z` and heading `v`. Note: momentum is
*negative* metric dual of velocity. -/
structure Wheel (h : Hall K) (e : Bool) (g : Background K) (z : Phase K) (v : K4) : Prop where
  time : h.d ^ s 604 ≤ Wing.sign e * v 0
  bound : h.d ^ s 604 * size v ≤ 1
  speed : size v ≤ 100 * |v 0|
  momentum : z.2 = -(g z.1 *ᵥ v)
  null : z.2 ⬝ᵥ v = 0
  energy : z.2 0 / v 0 ∈ Set.Icc 0.2 0.5
  peg : Hall.pPhi z.1 (Hall.spatialPart z.2) / z.2 0 ∈ Set.Icc (-6) (-4)

/-- Along one unit ride. -/
def Rolls (h : Hall K) (m : Model) (e : Bool) (g : Background K) : Prop :=
  let d := (Table.of h m).unit h e g
  ∀ {a}, Base h a.1 → |a.2| ≤ 10 → Wheel h e g (d.ride a) (d.heading a)

end

variable [Aperture] [Vista] [Bell] [Rider]

class Axle : Prop where
  rolls [AlmanacTables] [Zoom] [Desk] [Calendar] {p : Province} {w G} :
    p.OK → Taut w p.hall p.venue G →
    ∀ {v w'}, Air p.hall w' (G v) → 100 * fare Calendar.dw ≤ w' →
    ∀ m e, Rolls p.hall m e (G v)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Armor

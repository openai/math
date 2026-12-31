module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastBox

/-!
# Annular probe test

A sharp-weather criterion near the quiet annulus. In
`Wake`, the pose in pocket coordinates has good relative
depth resolution, even though in Cartesian coordinates
the motion may be quite large. We don't even constrain
the observer as long as all requirements including on
nomination are met.

Cf. `Stagecast.Finale`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Silo

variable [Request] [Design] [Forecast] [Block] [Zoom]

def wakeFee (y : Slip) (t : Toll) : ℝ :=
  10^8 * (t.cap + y.dialPrices.Δ)

/-- Relative depth and quiet through a probe. -/
def Wake (b : Brochure) (t : Toll) (a : K → Passport.Sky × K4) : Prop :=
  ∃ q : K → K4, Arc q ∧ ∃ r : K, 0 < r ∧ ∀ u ∈ delta,
    q u ∈ b.hall.ann.pocketBand ∧
    b.hall.ann.pocketChart (q u) = (a u).2 ∧
    2 * |q u 2| ≤ r ∧
    High (wakeFee b.slip t) (q u - q 0) ∧
    High (wakeFee b.slip t) ((q u 2 - q 0 2) / max |q 0 2| b.slip.dial.a) ∧
    ∀ x, |b.hall.level x| ≤ r →
      Passport.base b.nom (a u).1 x = b.hall.ann.gCart x

/-- Off other exposures. -/
def Silent (b : Brochure) (x : K4) : Prop :=
  |b.hall.level x| ≤ b.hall.d ^ s 630 / 100 ∧
    ¬ b.slip.dial.Admit b.hall.ann 1e9 x

namespace Order

/-- Probe test. Position is an arc and pulled nomination
passes. Quiet and relative depth as needed in the glider
layer. Other layers excluded by silence. -/
structure Awake (o : Order) (a : K → Passport.Sky × K4) : Prop where
  arc : Arc (fun u => (a u).2)
  nom (d) : Tabs.Solid Tabs.arc
    (fun u => Passport.base (o.e.day d).b.nom (a u).1 (a u).2)
  wake (d) : (o.lot d).All (fun j => j = 4 → Wake (o.e.day d).b o.toll a)
  silent (d) : (o.lot d).All (fun j => j ≠ 4 → ∀ u ∈ delta, Silent o.e.y.b (a u).2)

/-- All probes covered by broad or awake test. -/
def Aware (o : Order) (P : Tabs.Weather (Fin 3)) : Prop :=
  ∀ q ∈ P \ Passport.broad o.toll, ∃ a, o.Awake a ∧ q = Tabs.ray a

theorem aware_broad (o : Order) : o.Aware (Passport.broad o.toll) :=
  fun _ h => (h.2 h.1).elim

end Order

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Coupon.RangeLease
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.FacetKeel

/-!
# Motion tests for relay geometry

The tests use different sets of pose probes (arc motions of
pose pins) on different regions. Each test has a cost: motions
very small even at this rate should be free to add (`width`).
These probes are also intended to be good for following the
nominal metrics and solving for motion of the ray ancestry
(see `Rally`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open ZoomCalc Room Room.Zones Room.CapStage

/-- The motion tests to be used for proving regularity of the
constructive solver. We label them so we can check one set of tests
at a time, for exactly the waves in its intended application. -/
inductive VenueLane
  | cap
  | opening
  | porch
  | floor
  | face (p : Panel) (a : ℝ)

namespace VenueLane

def crop : VenueLane → Crop
  | floor | face .lower _ => .lower
  | _ => .full

def chooses (j : VenueLane) (r : Year.Rank) : Bool :=
  match j with
  | cap | opening => 6 ≤ r && r ≤ 8
  | porch | face .upper _ => 6 ≤ r && r ≤ 9
  | floor => r == 8
  | face .lower _ => 8 ≤ r && r ≤ 9
  | face .wide _ => r == 6 || r == 8

variable [Request] [Design] [Forecast] [Block] [Zoom]
variable (j : VenueLane) (c : Coupon) (μ : K) (z : KV 4 → K)

def cost : ℝ :=
  match j with
  | face .. => c.y.slip.x * SmoothBranching.ADS.c 90
  | _ => c.y.slip.x

variable [Grain] [Loom] [Facia] [Keel]

def probes : Roger :=
  let σ := c.y.hall.s
  let p := K.real Grain.p
  match j with
  | cap => (polarAt σ p).probes
  | opening => (upperAt σ p z).probes
  | porch => (Keel.pier c.y).lines.probes
  | floor => (lower σ p (c.y.twin 0 7.2)).probes
  | face P a => (c.face μ P).probes a

def paid [Peaks] : Prop :=
  match j with
  | cap | porch => c.Fresh
  | opening => c.Fresh ∧ IsTop c.y.hall z
  | floor => c.Lower ∧ c.y.slip.age = 0
  | face .wide a | face .upper a => c.Upper μ ∧ a ∈ levels
  | face .lower a => c.Lower ∧ a ∈ levels

/-- Stability and nominal regularity coupon for this test. -/
structure Runs : Prop where
  test : Test (j.probes c μ z)
  seat : ∀ a ∈ j.probes c μ z, ∀ t ∈ delta,
    0.04 ≤ c.y.hall.R (a t).2 ∨ 2 ≤ |(a t).2 3|
  width : ∀ a ∈ j.probes c μ z, ∀ b, Arc b →
    (∀ t ∈ delta, High (j.cost c) (b t - a t)) → b ∈ j.probes c μ z
  nom (d) : On (j.probes c μ z) (Function.uncurry (c.day d).nom)

end VenueLane

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay

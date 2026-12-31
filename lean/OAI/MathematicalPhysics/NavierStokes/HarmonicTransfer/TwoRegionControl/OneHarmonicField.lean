module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Input
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Chart
public import OAI.Analysis.AsymptoticField.Trajectory.Definition


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.TwoRegionControl

open Program Return Set Metric Analysis.AsymptoticField
open scoped FastCol

section
variable [Scale] [p : Params] [Capacity]

/-!
## Playing on the reserves

Velocity = command, and after the turn add the diagnosed breeze.
Here velocities and charts use slot coordinates.
The reserve targets use two flavors of control:

* On specific pieces (K and target), charts controlled through
  intermediate stages.
* On the possibly much larger patch, just a retention property
  to source material from a strip. We need retention under
  perturbations, expressed on approximate trajectories. Split at the turn
  to allow velocity jumps there.
-/

abbrev inTime := Icc tEnter tGap
abbrev preTime := Icc tLoad tTurn

/-- Command plus diagnosed breeze (shear and later). -/
def blown (u : Wave degree) (b : Wind) : Wind :=
  fun t x => command u t x + rSide • b t (toSide x)

/-- Rides in the side region, with change in velocity formula at the turn. -/
structure Outbound (u : Wave degree) (b : Wind) (L : Set AsymptoticVector3) (A : ℝ)
    (F : Wind) : Prop where
  pre : Rides preTime L A (command u) F
  sw : Rides swTime L A (blown u b) F
  loc : ∀ t ∈ Icc tLoad tBack, ∀ x ∈ L, ‖toSide (F t x)‖ ≤ wi 0.01

/-- Rides in the arrival region. -/
structure Inbound (u : Wave degree) (L : Set AsymptoticVector3) (A : ℝ) (F : Wind) : Prop
    extends Rides inTime L A (command u) F where
  loc : ∀ t ∈ inTime, ∀ x ∈ L, ‖F t x‖ ≤ ‖rSide‖

def followsNear (x : CCurve AsymptoticVector3) (I : Set 𝓡) (v : Wind) : Prop :=
  ∀ t ∈ I, ‖toSide (x t)‖ ≤ wi 0.005 → ‖x.d t - v t (x t)‖ ≤ (fee 288)⁻¹

/-- Protection. Arrival chart restores `reserve`. Outbound chart
reaches `Shore.target` from its prescribed starting positions. Also
the coarse strip retention under approximate dynamics. -/
structure Protect (u : Wave degree) (l : Shore) (b : Wind) : Prop where
  arrival : ∃ F, Inbound u reserve (fee 280) F ∧
    ∀ x ∈ reserve, F tEnter x = rSide • x ∧ F tGap x = rSide • x
  send : ∃ F, Outbound u b l.target (fee 280) F ∧
    ∀ x ∈ l.target, F tLoad x = ofSide (l.fromSub x) ∧ F tBack x = ofSide x
  strip_pre (x : CCurve AsymptoticVector3) :
    x.Reg preTime → followsNear x preTime (command u) →
    retained (toSide (x tTurn)) → retained (toSide (x tLoad))
  strip_sw (x : CCurve AsymptoticVector3) :
    x.Reg swTime → followsNear x swTime (blown u b) →
    toSide (x tBack) ∈ l.patch → retained (toSide (x tTurn))

/-- As with the packed routes, we ask for protection in case of
valid diagnostic data and actuation according to them. -/
def Protects (r : Rule) (l : Shore) : Prop :=
  ∀ ⦃b B⦄, Breeze b → Cove l B → Protect (r.respond b (r.recode B)) l b

/-!
## Motion of the aperture

Given client data and a command wave, we describe how an entire
thin region moves (through stretches, dwells, scan and reset).
We use side units, slot time. Include the diagnosed breeze for
the second part. See II §CW.a. Our width powers and margins,
timing and dwell/pilot options are tuned to application in IV.
-/

abbrev apertureTime := Icc tApproach tPack
abbrev approachTime := Icc tApproach tDwell
abbrev departTime := Icc tDepart tPack

/-- Prescribed scales for the stretches, in slot time. -/
structure Ramps where
  down : 𝓡 → 𝓡
  up : 𝓡 → 𝓡

structure Ramps.Good (r : Ramps) (Q : 𝓡) : Prop where
  down_ni : NearlyInternalOn r.down approachTime
  down_anti : AntitoneOn r.down approachTime
  down_start : r.down tApproach = Q
  down_finish : r.down tDwell = 1
  up_ni : NearlyInternalOn r.up departTime
  up_mono : MonotoneOn r.up departTime
  up_start : r.up tDepart = 1
  up_finish : r.up tPack = Q

/-- Geometry of `F` as map from aperture labels: at stretch
factor `k`, compare to the diagonal map `stretch k`. -/
structure Stretched (Q k : 𝓡) (F : AsymptoticVector3 → AsymptoticVector3) : Prop where
  jet (v) (hv : v ∈ aperture Q) :
    JetBound (closedBall 0 ((e 201)⁻¹)) (F ∘ stretch k⁻¹) (stretch k v) 1
  lip {v w} (hv : v ∈ aperture Q) (hw : w ∈ aperture Q) :
    ‖F v - F w‖ ≤ e 201 * ‖stretch k v - stretch k w‖
  co {v w} (hv : v ∈ aperture Q) (hw : w ∈ aperture Q) :
    ‖stretch k v - stretch k w‖ ≤ e 201 * ‖F v - F w‖

/-- Velocity in side units. -/
def stream (u : Wave degree) : Wind :=
  fun t x => rSide⁻¹ • command u t (ofSide x)

/-- Sweep of the aperture. Trajectories are for the commanded velocity
before the turn and breeze-added velocity after. Includes endpoint
conditions, chart geometry during stretch and dwell; and shear geometry
for `d.pilot`. -/
structure Sweep (u : Wave degree) (d : Base) (r : Ramps) (b : Wind) (F : Wind) : Prop where
  ni : NearlyInternalOn (Function.uncurry F) (apertureTime ×ˢ aperture d.Q)
  reg (t) (ht : t ∈ apertureTime) : RegularOn (F t) (aperture d.Q)
  det (t) (ht : t ∈ apertureTime) (v) (hv : v ∈ aperture d.Q) :
    (jacobianWithin univ (F t) v).det = 1
  loc (t) (ht : t ∈ apertureTime) (v) (hv : v ∈ aperture d.Q) :
    ‖F t v‖ ≤ wi 0.01
  pre (v) (hv : v ∈ aperture d.Q) :
    CTraj (stream u) (fun t => F t v) (Icc tApproach tTurn)
  sw (v) (hv : v ∈ aperture d.Q) :
    CTraj (stream u + b) (fun t => F t v) (Icc tTurn tPack)
  sound_pre : Sound preTime (fun _ => swBall) 1 (e 139) (stream u)
  sound_sw : Sound swTime (fun _ => swBall) 1 (e 139) (stream u + b)
  start : EqOn (F tApproach) (stretch d.Q) (aperture d.Q)
  finish : EqOn (F tPack) (stretch d.Q) (aperture d.Q)
  approach (t) (ht : t ∈ approachTime) : Stretched d.Q (r.down t) (F t)
  depart (t) (ht : t ∈ departTime) : Stretched d.Q (r.up t) (F t)
  dwell (t) (ht : t ∈ Dwell.window) : EqOn (F t) (d.dwell.chart t) (aperture d.Q)
  shear : ∃ G, Shear.Shape d.pilot G ∧
    ∀ t ∈ Shear.window, EqOn (F t) (G t) (aperture d.Q)

/-!
## Payload for carrying arrays

Compare the carry estimates in Paper II §24 (CW:carry).
We specify whole families of trajectories that can be used to
transport packets. Here the "slabs" are regions of labels for the
arrays; see `Input` for positions prescribed at loading and unloading.
These positions incorporate the slot-to-slot scaling and are attained
**exactly**, at the level of the diagnosed dynamics.

For spatial estimates there are two scales: the expensive `Q`, used for
stretching, and a price (large coarse power), independent of `Q` and
much smaller than `Q`. Ordinary sup and derivative costs are in terms
of the price; so are the widths used for full jet estimates and buffers.
The sizes of the images of the slabs can vary a lot, and we use a
common resolution scale at each time:

* jets of positive order gain this scale;
* slabs are separated according to this scale;
* except during the aperture motion, when the positive and negative
  slabs need only have clearance `Q⁻¹` at price.

Also keep an inverse Lipschitz bound on each slab, paying `Q` at price.
Through the aperture, keep stronger geometry on a whole thin region,
as specified in `Sweep`.
-/

abbrev carryFee := fee 320

/-- Packed positions to travel together. -/
def seat (q : 𝓡) (s : AsymptoticVector3) : AsymptoticVector3 :=
  squeeze q (fullStretch (q ^ 4) s)

/-- Charts for the carry. Outbound and inbound use slab labels and
slot coordinates. The aperture chart instead uses labels prior to
scaling Y, and side units. -/
structure Trip where
  send : Fin 3 → Wind
  receive : Fin 3 → Wind
  openChart : Wind

/-- Where packets emerge from the return (arrival units). -/
def Trip.arrival (c : Trip) (i) (s) := rSide⁻¹ • c.receive i tEnter s

/-- Carrying the slabs. -/
structure Carries (u : Wave degree) (d : Base) (r : Ramps) (b : Wind)
    (B : ReturnData) (c : Trip) : Prop where
  send (i) : Outbound u b (slab i) carryFee (c.send i)
  receive (i) : Inbound u (slab i) carryFee (c.receive i)
  start (i) (s) (hs : s ∈ slab i) :
    c.send i tLoad s = ofSide (loadAt d.Q i s)
  finish (i) (s) (hs : s ∈ slab i) :
    c.receive i tGap s = rSide • unpackAt d.Q i s
  seated (i) (s) (hs : s ∈ slab i) :
    c.send i tPlace s = ofSide (seat d.q s) ∧
    c.receive i tUnpack s = rSide • Nscl • seat d.q s
  aligned (i) (s) (hs : s ∈ slab i) :
    c.arrival i s ∈ coveBall ∧ c.send i tBack s = ofSide (B (c.arrival i s))
  bunch {i j x y} (hx : x ∈ slab i) (hy : y ∈ slab j) :
    ‖c.arrival i x - c.arrival j y‖ ≤ (fee 318)⁻¹
  aperture : Sweep u d r b c.openChart
  passes (i) (t) (ht : t ∈ apertureTime) (s) (hs : s ∈ slab i) :
    c.send i t s = ofSide (c.openChart t (aim d.Q s))
  send_res (t) (ht : t ∈ Icc tLoad tBack) :
    ∃ δ, Resolution d.Q carryFee δ (t ∈ Ioo tApproach tPack) (fun i => c.send i t) ∧
      (t ∈ Icc tLoad tPack → δ = 1) ∧ (t = tBack → δ = ‖d.q‖⁻¹)
  receive_res (t) (ht : t ∈ inTime) :
    ∃ δ, Resolution d.Q carryFee δ False (fun i => c.receive i t) ∧
      (t = tGap → δ = 1) ∧ (t = tEnter → δ = ‖d.q‖⁻¹)

abbrev mainRoom : Set AsymptoticVector3 := closedBall 0 ‖mainRadius‖

/-- Transit through to the main region (for a separate family of
packets). In slot units. The localization separates these paths
from those in `Outbound`. -/
structure Transit (u : Wave degree) (F : Wind) : Prop
    extends Rides preTime mainRoom (fee 280) (command u) F where
  start : EqOn (F tLoad) id mainRoom
  finish : EqOn (F tTurn) id mainRoom
  loc : ∀ t ∈ preTime, ∀ x ∈ mainRoom, ‖toSide (F t x)‖ = 1
  co (t) (ht : t ∈ preTime) {x y} (hx : x ∈ mainRoom) (hy : y ∈ mainRoom) :
    ‖x - y‖ ≤ fee 280 * ‖F t x - F t y‖

/-! ## The workspace result -/

/-- Payload: the tasks of our command rule.

* Admissibility for matching.
* Performance of programs, in particular suppression in the main region.
* Protection of reserves.
* Transit to main, with a fixed chart.
* Sweep and reset.
* Carrying the slabs through the aperture and aligning for return.

The performance, transit and sweep are on the whole actuator box.
For protection and carrying we use the true recoding for the given return.
-/
structure Plays (r : Rule) (l : Shore) (d : Base) (s : Ramps) (F : Wind) : Prop where
  adm : Admissible r l
  performs : Performs r d
  protects : Protects r l
  transit {b a} : Breeze b → a ∈ anchorBox → Transit (r.respond b a) F
  ramps : s.Good d.Q
  sweep {b a} : Breeze b → a ∈ anchorBox → ∃ G, Sweep (r.respond b a) d s b G
  carry {b B} : Breeze b → Cove l B →
    ∃ c, Carries (r.respond b (r.recode B)) d s b B c

end

/-- Can build a rule with these tasks. A goal of the CW construction. -/
class CanPlay [Scale] [p : Params] : Prop where
  play [Capacity] (cap : p.K 1040 ≤ degree) {l : Shore} {d : Base} :
    l.Good → d.Good → ∃ r s F, Plays r l d s F

open Filter

/-- Existence of a rule serving two working regions (`Plays`),
given `Shore` and `Base` data, degree and exponent separation. -/
def Result : Prop :=
  Filter.Eventually (fun p : Params =>
    ∀ [Scale] [Capacity], p.K 1040 ≤ degree →
    ∀ (l : Shore) (d : Base), l.Good → d.Good →
    ∃ r s F, Plays r l d s F) separated

class ReadyForResult : Prop where
  get : Filter.Eventually (fun _ : Params => ∀ [Scale], CanPlay) separated

theorem resultProof [ReadyForResult] : Result := by
  filter_upwards [ReadyForResult.get]
  intro p hp _ _ cap _ _ hl hd
  exact hp.play cap hl hd

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes

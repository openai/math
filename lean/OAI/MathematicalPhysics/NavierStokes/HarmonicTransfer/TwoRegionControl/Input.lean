module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.Rule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.MovingLoop
public import OAI.Analysis.AsymptoticField.Flow.Definition

/-!
# Inputs for building the command rule

The client gives degree-two commands on certain windows. The dwell
command has to come with charts for passing packets through; and
the client can choose a modulation of the shear rate. In addition the
ratio `Q` is for stretching and is given by a fourth root.

These inputs determine slots' command tasks (`Performs`),
stretch and passenger geometry. We define also the labels
("slabs") and a resolution condition for their travel,
and regions for protection.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.TwoRegionControl

open Program Set Metric Analysis.AsymptoticField
open scoped FastCol

variable [Scale] [p : Params]

/-- Pulse in slot coordinates normalized at radius one; chart of
trajectories, in side units and slot time. -/
structure Dwell where
  pulse : Wave 2
  chart : Wind

namespace Dwell

abbrev window := Icc tDwell tTurn
abbrev sideBall : Set AsymptoticVector3 := closedBall 0 (wi 0.65)
abbrev mainBall : Set AsymptoticVector3 := closedBall (Pi.single 2 (-1)) (wi 0.65)

def velocity (d : Dwell) : Wind :=
  fun t x => rSide⁻¹ • VJet.ceval (d.pulse t) (ofSide x)

/-- Volume-preserving dwell chart given on region `U`, with jet
and bi-Lipschitz control and both endpoints returning each label
to itself. -/
structure Flows (d : Dwell) (U : Set AsymptoticVector3) : Prop where
  ni : NearlyInternalOn (Function.uncurry d.chart) (window ×ˢ U)
  reg (t) (ht : t ∈ window) : RegularOn (d.chart t) U
  traj (x) (hx : x ∈ U) : CTraj d.velocity (fun t => d.chart t x) window
  jet (t) (ht : t ∈ window) (x) (hx : x ∈ U) :
    JetBound (closedBall 0 ((e 201)⁻¹)) (d.chart t) x 1
  bilip (t) (ht : t ∈ window) {x y} (hx : x ∈ U) (hy : y ∈ U) :
    ‖d.chart t x - d.chart t y‖ ≤ e 201 * ‖x - y‖ ∧
      ‖x - y‖ ≤ e 201 * ‖d.chart t x - d.chart t y‖
  det (t) (ht : t ∈ window) (x) (hx : x ∈ U) : (jacobianWithin univ (d.chart t) x).det = 1
  start : EqOn (d.chart tDwell) id U
  finish : EqOn (d.chart tTurn) id U

structure Good (d : Dwell) : Prop where
  active : Active tDwell tTurn d.pulse (e 172)
  side : Flows d sideBall
  main : Flows d mainBall
  side_norm (t) (ht : t ∈ window) (x) (hx : x ∈ sideBall) : ‖d.chart t x‖ ≤ wi 0.01
  main_norm (t) (ht : t ∈ window) (x) (hx : x ∈ mainBall) : ‖d.chart t x‖ = 1

end Dwell

/-- Client-specified data. Pulses normalized at radius one. -/
structure Base where
  gap : Wave 2
  dwell : Dwell
  main : Wave 2
  pilot : 𝓡 → 𝓡
  q : 𝓡

/-- Stretch factor. -/
abbrev Base.Q (d : Base) := d.q ^ 4

/-- Lower bound on the stretch factor. -/
structure Pull (q : 𝓡) : Prop where
  pos : 0 < q
  big : Real.exp (p.B 400) ≤ ‖q ^ 4‖

/-- Compatible sizes, dwell geometry and timing. -/
structure Base.Good (d : Base) : Prop where
  gap : Active tGap tLoad d.gap (e 145)
  dwell : d.dwell.Good
  main : Active tTurn tReset d.main (e 210)
  pilot : Shear.Pilot d.pilot
  q : Pull d.q

/-!
## Playing clients' pulses

How well the early command realizes each requested program in
coefficients and on the main region. Also the costs away from the
gap, and the simultaneous prescription during the active scan.
-/

section

open VJet (ccut cscale ceval)
open scoped FastCol FastVJet Matrix Matrix.Norms.Elementwise FastMatrix

variable [Capacity]

/-- The issued velocity (slot units). -/
def command (u : Wave degree) : Wind := fun t x =>
  VJet.ceval (u t) (Rc⁻¹ • x)

/-- On the active scan, command the linear drive on the side
(up to interpolation error as in `Interp`). -/
def Drives (u : Wave degree) (d : Base) : Prop :=
  ∃ i : Interp, ∃ L : AsymptoticMatrix3 →L[𝓡] Coef 2, ‖L‖ ≤ 1 ∧
    ∀ t ∈ Shear.scan,
      u t = i.blend (d.main t, L (Shear.drive d.pilot t)) ∧
      ∀ x, VJet.ceval (L (Shear.drive d.pilot t)) x = Shear.drive d.pilot t *ᵥ x

/-- Fidelity of a single command to the specification `d`. -/
structure Performance (u : Wave degree) (d : Base) : Prop where
  gap : ∀ t ∈ Icc tGap tLoad, u t = VJet.ccut degree (VJet.cscale Rc (d.gap t))
  dwell : ∀ t ∈ Dwell.window, u t = VJet.ccut degree (VJet.cscale Rc (d.dwell.pulse t))
  cost : ∀ t ∉ Ioo tGap tLoad, ‖u t‖ ≤ e 170
  main : ∀ t ∈ swTime,
    ‖VJet.cscale (mainRadius / Rc) (u t) - VJet.ccut degree (VJet.cscale mainRadius (d.main t))‖ ≤
      Real.exp (-(p.B 1030))
  scan : Drives u d

/-- Command-only properties, not requiring that the actuator
correspond to actual return data. -/
structure Performs (r : Rule) (d : Base) : Prop where
  issues {b a} : Breeze b → a ∈ anchorBox → Performance (r.respond b a) d
  suppresses : Suppresses r d.main tTurn
  main_lip {b b' a a' δ} :
    Breeze b → Breeze b' → a ∈ anchorBox → a' ∈ anchorBox →
    BreezeDist b b' δ → ‖a - a'‖ ≤ δ →
    ∀ t ∈ swTime,
      ‖VJet.cscale (mainRadius / Rc) (r.respond b a t - r.respond b' a' t)‖ ≤
        Real.exp (-(p.B 1030)) * δ

end

/-!
## Aperture and slab coordinates

* `v` in the `aperture`: a position at unit stretch.
* `s` in a `slab`: like `v`, but Y-coordinate multiplied by `Q`.
  Thus convert by `aim`.
* At full stretch the packet is at the stretched position:
  `v` transformed by `stretch Q`.

The labels in `slab 0` and `slab 1` are positive- and negative-normal
respectively. There is also a backup, `slab 2`, about one width
(enlarged) away in the Z coordinate.
See Paper II §CW; in particular CW.r4 for the diagonal maps and
buffer rooms. Endpoints at the loading and unloading rooms are also
specified here.
-/

def aim (Q : 𝓡) (s : AsymptoticVector3) : AsymptoticVector3 := ![s 0, s 1, Q⁻¹ * s 2]

def stretch (k : 𝓡) (v : AsymptoticVector3) : AsymptoticVector3 := ![k⁻¹ * v 0, v 1, k * v 2]

def fullStretch (Q : 𝓡) (s : AsymptoticVector3) : AsymptoticVector3 := ![Q⁻¹ * s 0, s 1, s 2]

def squeeze (a : 𝓡) (x : AsymptoticVector3) : AsymptoticVector3 :=
  ![a ^ 2 * x 0, a⁻¹ * x 1, a⁻¹ * x 2]

/-- Depths (powers of H⁻¹). -/
abbrev depth (r : ℝ) := cpowN (-(r * p.S 185))

/-- Thin aperture in side units, prior to any stretch. -/
def aperture (Q : 𝓡) : Set AsymptoticVector3 :=
  {v | ‖v 0‖ ≤ wi 0.969 ∧ ‖v 1‖ ≤ wi 0.969 ∧ ‖Q * v 2‖ ≤ ‖depth 0.1‖}

/-- Centers for the room-by-room squeeze. -/
def axis (i : Fin 3) : AsymptoticVector3 :=
  ![Pi.single 2 (depth 0.05), Pi.single 2 (-(depth 0.05)), Pi.single 1 (width 0.97)] i

/-- Three slabs of labels; these are scaled-label coordinates,
not actual packet positions. -/
structure InSlab (i : Fin 3) (s : AsymptoticVector3) : Prop where
  x : ‖s 0‖ ≤ wi 0.998
  z : ‖s 1 - axis i 1‖ ≤ wi 0.998
  depth_le : ‖s 2‖ ≤ ‖depth 0.1‖
  depth_ge : i ≠ 2 → ‖depth 100‖ ≤ ‖s 2‖
  pos : i = 0 → 0 < s 2
  neg : i = 1 → s 2 < 0
  backup : i = 2 → ‖s 2‖ ≤ ‖depth 101‖

def slab (i : Fin 3) : Set AsymptoticVector3 := {s | InSlab i s}

/-- Room center with X offset. -/
def hub (i : Fin 3) : AsymptoticVector3 :=
  axis i + Pi.single 0 ((i : ℕ) * width 0.96)

/-- Coordinates within squeezed room. -/
def content (Q : 𝓡) (i : Fin 3) (s : AsymptoticVector3) : AsymptoticVector3 :=
  squeeze (Nscl ^ 3) (fullStretch Q s - axis i)

/-- Start of loading, in side units. -/
def loadAt (Q : 𝓡) (i : Fin 3) (s : AsymptoticVector3) : AsymptoticVector3 :=
  hub i + content Q i s

/-- After unpacking, in arrival units. -/
def unpackAt (Q : 𝓡) (i : Fin 3) (s : AsymptoticVector3) : AsymptoticVector3 :=
  hub i + Nscl • content Q i s

/-- Geometry of traveling slabs at one time.
`tight` indicates permission for a tighter gap.
`A` is the price and `δ` is the resolution scale. -/
structure Resolution (Q : 𝓡) (A δ : ℝ) (tight : Prop)
    (F : Fin 3 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  scale : δ ∈ Icc (‖Q‖⁻¹) 1
  positive (i) (s) (hs : s ∈ slab i) :
    JetBound (closedBall 0 A⁻¹) (fun x => F i x - F i s) s (A * δ)
  co (i) {x y} (hx : x ∈ slab i) (hy : y ∈ slab i) :
    ‖x - y‖ ≤ A * ‖Q‖ * ‖F i x - F i y‖
  gap {i j} (h : i ≠ j) {x y} (hx : x ∈ slab i) (hy : y ∈ slab j) :
    ‖Q‖⁻¹ ≤ A * ‖F i x - F j y‖
  span {i j} (h : i ≠ j) {x y} (hx : x ∈ slab i) (hy : y ∈ slab j)
    (ok : tight → i = 2 ∨ j = 2) :
    δ ≤ A * ‖F i x - F j y‖

/-!
## Regions protected for the return

Two units: arrival (near slot center), and side. Work relative to
the respective center; length unit `rSide`.

In Paper II, these regions are used not just for packet alignment
but to leave material available. Compare CW.r2; we include here
some strengthened containment needed in the application (Paper IV,
GV). The clearance margins include **order** clearance in the second
coordinate of `IsStrip`; for virtually everything else we can just
use (power) norm sizes. For that coordinate we build in one small
norm buffer so that tiny displacements don't affect the predicate.
-/

/-- Reserve (K), arrival units. -/
def reserve : Set AsymptoticVector3 :=
  closedBall (Pi.single 0 (width 0.80)) (wi 0.805)

/-- Remove graph, side units. -/
def Shore.flat (l : Shore) (x : AsymptoticVector3) : AsymptoticVector3 :=
  x - Pi.single 2 (l.g x)

/-- Portion at the end requiring strip retention. -/
def Shore.patch (l : Shore) : Set AsymptoticVector3 :=
  {x | ‖plane x‖ ≤ wi 0.9 ∧ ‖l.flat x 2‖ ≤ (e 194)⁻¹}

/-- Portion at the end requiring a chart back to the subreserve.
This one is opposite K via the return. -/
def Shore.target (l : Shore) : Set AsymptoticVector3 :=
  {x | ‖plane x - Pi.single 0 (l.s * width 0.80)‖ ≤ ‖l.s‖ * wi 0.804 ∧
      ‖l.flat x 2‖ ≤ (e 194)⁻¹}

/-- Shift toward subreserve, in side units. -/
def toSub : AsymptoticVector3 := Pi.single 1 (width 0.82)

/-- Starting position for the target chart. -/
def Shore.fromSub (l : Shore) (x : AsymptoticVector3) : AsymptoticVector3 :=
  l.flat x + toSub

/-- Strip of interest with normal thickness r. -/
structure IsStrip (r : ℝ) (x : AsymptoticVector3) : Prop where
  first : ‖x 0‖ ≤ wi 0.85
  second : ∃ z : 𝓡, |z| ≤ 1.04 * width 0.82 ∧ ‖x 1 - z‖ ≤ wi 0.85
  last : ‖x 2‖ ≤ r

/-- Strip retained. -/
abbrev retained := IsStrip (wi 0.92)

/-- Thin strip. -/
abbrev thin := IsStrip ((e 194.5)⁻¹)

/-- Once packed, travel as a unit on this tiny ball in side units.
Although packing uses a potentially late length `Q⁻¹`, it does
not enter the radius for travel. -/
abbrev packed : Set AsymptoticVector3 := closedBall 0 (Real.exp (-(p.B 307)))

end HarmonicTransfer.TwoRegionControl

end

end OAI.MathematicalPhysics.NavierStokes

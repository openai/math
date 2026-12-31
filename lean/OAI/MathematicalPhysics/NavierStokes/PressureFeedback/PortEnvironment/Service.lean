module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.RightInverseStations
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Forecast
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacementNeck
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Armor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.ProbeBudget.World


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.PortEnvironment

/-!
## K day geometry from placement certificates

In addition to a regular volume-preserving placement and rate and
clock hypotheses, check:

* temporal jets are affordable at each time through a width strictly
  larger than the ledger day (as certified by reboot);
* position has *some* finite uniform-price jets through spatial widths;
* pair displacement obeys a joint real-motion bound through spatial
  shifts;
* the raw frame satisfies a real bound.

This will let us charge the ribbons (`ReceiptProof`) without checking
all mixed jets directly.
-/

section

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale]

local notation "Vec" => 𝓡 × AsymptoticVector3 → AsymptoticVector3

structure Charge (L : MovingDomain.Ledger AsymptoticVector3)
    (Y : Vec) (r : 𝓡 → ℝ) (P C : ℝ) : Prop where
  ok : L.OK
  reg : RegularOn Y L.dom
  det : ∀ q ∈ L.dom, (MovingDomain.frame Y q).det = 1
  pos : 0 ≤ P
  cost : 1 ≤ C
  small : ∀ t ∈ L.clock.dom, P * L.clock.span t < 1
  span : ∀ t ∈ L.clock.dom, L.clock.span t < r t
  day : ∀ t ∈ L.clock.dom, ∀ s, L.clock.same t s → r s = r t
  catchJets : ∀ t ∈ L.clock.dom, Geo.Catch Y (MovingDomain.fibre L.dom t) t (r t) P
  filed : ∃ A, ∀ q ∈ L.dom, JetBound {v | ‖L.cap q.1 v‖ ≤ 1} (fun a => Y (q.1, a)) q.2 A
  bound : ∀ q ∈ L.dom, ‖MovingDomain.frame Y q‖ ≤ C

structure Receipt (L : MovingDomain.Ledger AsymptoticVector3) (Y : Vec) (r : 𝓡 → ℝ) (P C : ℝ) : Prop
    extends Charge L Y r P C where
  joint : ∀ t a b v, (t, a) ∈ L.dom → (t, b) ∈ L.dom → ‖L.cap t v‖ < 1 →
    ‖(Y (t, a+v) - Y (t, b+v)) - (Y (t, a) - Y (t, b))‖ ≤ ‖Y (t, a) - Y (t, b)‖

end

/-!
## Placement witnesses for solver installation

These are claims **on placements**, to request from prior
stages to pay for solver access. Not the hypotheses of the
solver itself.
-/

section

open MovingDomain Analysis.AsymptoticField StressInverse Set Cadence PressureFeedback
open ReferenceMotion
open BufferedCylinder (Day Hall Appointment)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] [BufferedCylinder.Day]
  [BufferedCylinder.Hall] [Encore] [Act] [BufferedCylinder.Appointment]
variable [Material.Farm] [LaunchLabels.Address]
variable [Plate] [Repinning.Base]

namespace Launch

/-- Air field seen by labels of a prospective reference placement. -/
def air (L : PortEnvironment.Launch) (Y : Vec) (x : Repinning.Pack) (q : ST) :=
  x.shorter L.track L.node q.1 (Y q)

/-- Basic motion properties to certify on input. -/
structure Berth (L : PortEnvironment.Launch) (Y : Vec) (x : Repinning.Pack) : Prop where
  law : MovingDomain.Euler L.domain L.work Y (L.air Y x) 0
  cage : ∀ q ∈ L.domain, ‖Y q‖ ≤ 1
  core {q} : q ∈ L.domain → q.1 ∈ after L.activate →
    MovingDomain.curlY Y (MovingDomain.dot Y) q ≠ 0 → q.2 ∈ yard L.inner
  tangent {q} : q ∈ L.domain → ∀ i j : Fin 3, i ≠ 2 → j ≠ 2 →
    ((MovingDomain.frame Y q)ᵀ * Geo.skew Y q * MovingDomain.frame Y q) i j = 0
  close {q} : q ∈ L.domain → q.1 ∈ after L.activate →
    ‖Y q - Plate.y 0 q‖ ≤ Real.exp (-p.B 303) / d₁ 0 q.1

end Launch

namespace Bearing

/-- Price entering cheap late placements. -/
abbrev late := Real.exp (p.B 539)
abbrev roomy := {v : AsymptoticVector3 | ‖v‖ ≤ late⁻¹ ∧ ‖v 2‖ ≤ Real.exp (-2 * p.B 800)}

abbrev testCap (t : 𝓡) := cap Tier.K.H (Era.cap t)

def anchored (Y : Vec) (ψ : AsymptoticVector3 → AsymptoticVector3) (q : ST) :=
  MovingDomain.frame Y q * (jacobianWithin univ ψ q.2)⁻¹

/-- Static reanchor. In particular the horizontal columns are unit-priced. -/
structure Box (ψ : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn ψ (yard 8)
  onto : BijOn ψ (yard 8) (yard 8)
  close : ∀ x ∈ yard 8, ‖ψ x - x‖ ≤ Real.exp (-p.B 303)
  vertical : ∀ x ∈ yard 8, ψ x 2 = x 2
  shoulder : ∀ x ∈ yard 8, ∀ i : Fin 3, i ≠ 2 →
    ‖jacobianWithin univ ψ x *ᵥ asymptoticUnitVec i - asymptoticUnitVec i‖ ≤ 1
  density : ∀ x ∈ yard 8, ‖(jacobianWithin univ ψ x).det - 1‖ < 1
  roomy : ∃ A, ∀ x ∈ yard 8, JetBound roomy ψ x A

variable [WindingPlacement.Interlude]

abbrev old := Real.exp (p.B 507)

abbrev depth := d₂ true nodeV

/-- K bearing includes a static anchor and extra catch estimates at high depth.
Workspace `K.domain` initially tests active lanes in yard 8,
eventually the whole of yard 8. -/
structure K (Y : Vec) (ψ : AsymptoticVector3 → AsymptoticVector3)
    (x : Repinning.Pack) : Prop extends Launch.K.Berth Y x where
  box : Box ψ
  reverse : Box (Function.invFunOn ψ (yard 8))
  vortex : ∀ q ∈ Launch.K.domain,
    ‖MovingDomain.curlY Y (MovingDomain.dot Y) q‖ ≤ old / depth q.1
  dawn : ∀ t ∈ Launch.K.clock.dom, Real.exp (p.B 500) ≤ depth t →
    Geo.Catch Y (MovingDomain.fibre Launch.K.domain t) t (Real.exp (-p.S 208)) (Real.exp (p.S 208.6))
  corridor : ∀ q ∈ Launch.K.domain, MovingDomain.curlY Y (MovingDomain.dot Y) q ≠ 0 →
    let B := Geo.bar (depth q.1) (anchored Y ψ q)
    ‖B‖ ≤ old ∧ ‖B⁻¹‖ ≤ old
  receipt : Receipt ⟨Launch.K.clock, testCap, Launch.K.domain⟩ Y
    (fun t => Ports.reach t / Real.exp (p.B 356)) (Real.exp (p.B 356)) (Real.exp (p.B 811.8))
  after : ∀ q ∈ Launch.K.domain, t1.gate nodeQ ≤ q.1 →
    ‖anchored Y ψ q‖ ≤ late
  epochRoom : ∃ A, ∀ q ∈ Launch.K.domain, q.1 ∈ StressInverse.after Launch.K.activate →
    JetBound roomy (fun a => Y (q.1, a)) q.2 A

/-- Candidate labels for the P mask. -/
abbrev beard := {x | ‖Material.Farm.garden.mark x - 6.22‖ < 1}
abbrev tower := Icc (Slot.phi 0) (Slot.phi 0.5)

abbrev priceP := Real.exp (p.B 331)
abbrev widthP := Real.exp (-p.B 432)
abbrev timeP (t : 𝓡) := Ports.reach t / Real.exp (p.B 330)

/-- P bearing includes extra tests along the beacon. -/
structure P (Y : Vec) (x : Repinning.Pack) : Prop extends Launch.Strip.Berth Y x where
  hero : ∀ t ∈ Launch.Strip.clock.dom,
    Geo.Hero Y (yard 8) t (d₁ nodeStar t) priceP (timeP t) widthP
  facing : ∀ t ∈ tower, ∀ x ∈ beard,
    ‖MovingDomain.frame Y (t, x) - MovingDomain.frame (Plate.y 0) (t, x)‖ ≤ Real.exp (-p.B 340)
  turn : ∀ t ∈ tower, ∀ x ∈ beard, ∀ i,
    ‖Geo.dh i (MovingDomain.frame Y) (t, x)‖ ≤ priceP

end Bearing

end

/-!
## Installer services

Complete environments for utilizing the right inverse.
`Served`: supplies a world and masks for any choice of observation patch.

E: no requirements on caller geometry.
P: supply P bearing; pack priced already as in Ghost.
K: supply K bearing; pack priced already as in Strip.
Take solar sky with specific wakefulness input;
optional temporal sky if its dwell condition holds.
-/

section

open Cadence Analysis.AsymptoticField Ports Set MovingDomain StressInverse PressureFeedback
open BufferedCylinder (Day Hall Signal Appointment)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [p : Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Encore] [Act]
variable [BufferedCylinder.Signal] [BufferedCylinder.Appointment]
  [Material.Farm] [LaunchLabels.Address]

variable [Return.Baseline]

structure Served (L : Launch) (c : Cargo) : Prop where
  world : (L.desk c).World
  loaded : Loaded L (L.desk c)

open ReferenceMotion Repinning
variable [Plate] [Base]

class ServiceE [JoinedLayer.Page] : Prop where
  served {L : Launch} (h : L.tier = .E) : Served L cargoE

class ServiceP : Prop where
  served {Y x} (fee : Cheap Launch.Ghost.dial x)
      (hy : Bearing.P Y x) : Served .Strip (cargoP Y)
  tape {Y x} (hy : Bearing.P Y x) :
    let d := Launch.Strip.desk (cargoP Y)
    ∀ t ∈ d.U, Geo.Tape (d.L.day t) Y (d₁ nodeStar t) d.tier.G

class ServiceK [WindingPlacement.Interlude] : Prop where
  served {Y ψ x sun moon} (fee : Cheap Launch.Strip.dial x)
      (hy : Bearing.K Y ψ x) (hs : Era.Sun sun)
      (hwa : Awake (Era.sun sun) Y) (hm : ∀ c ∈ moon, Era.Moon c) :
    Served .K (cargoK Y ψ sun moon)

end

end PressureFeedback.PortEnvironment

end

end OAI.MathematicalPhysics.NavierStokes

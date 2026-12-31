module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Armor
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Clearance
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.Isle


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField Set MovingDomain Orr StressInverse
open Material (Farm)
open scoped FastCol Matrix Matrix.Norms.Elementwise

set_option autoImplicit false

variable [Scale]

/-!
## Runs for P/Q sales

Local Cartesian sets: the land is a subset of label space where
we request transactions. Both types of run (ordinary, beacon) ask
for spatial pricing through "paid" rates, with a view to actuator
dial legality. For beacon we use a dedicated temporal width.
These widths are for active times; pricing through the whole epoch
is handled separately.
-/

namespace ApertureScript

variable [Params]

abbrev budget (t : Tier) := t.fee 307.5 338.5 542

export PortEnvironment.Watch (scan)

def lot (d : ProbeBudget) (land : Set AsymptoticVector3) : MovingDomain.Sheet AsymptoticVector3 :=
  (space d.tier.H d.tier.payZ).restrict land

def slowRun (d : ProbeBudget) (land : Set AsymptoticVector3) : Orr.Run AsymptoticVector3 :=
  ⟨⟨d.days, d.clock.width⟩, lot d land⟩

def fastRun (d : ProbeBudget) (land : Set AsymptoticVector3) : Orr.Run AsymptoticVector3 :=
  ⟨⟨scan, fun _ => {v | ‖v‖ ≤ (budget d.tier)⁻¹}⟩, lot d land⟩

end ApertureScript

namespace LeadingFrame
open ApertureScript NonlinearStack

lemma Runs.cd {D : Set 𝓡} {p : Path} (h : Runs D p) (o : IsOpen D) {t} (ht : t ∈ D) :
    HasRegularDerivAlongAt t 1 (fun t => (p t).1) (A (p t) * (p t).1) := by
  rw [A_frame (h.det _ ht)]
  exact HasRegularDerivAlongAt.of_hasDerivAt (h.reg.fst.regAt (o.mem_nhds ht)) (h.deriv _ ht)

/-- A running deformation and a valid launch frame give a good seat.
In particular the frame satisfies the evolution law. -/
theorem Runs.good {D : Set 𝓡} {p : Path} {f : GramTriple} {a : 𝓡}
    (h : Runs D p) (hD : IsOpen D) (ho : D.OrdConnected) (ha : a ∈ D) (hf : f.Valid) :
    (seat a f p).Good D where
  launch := ha
  open' := hD
  ord := ho
  reg := by
    have mv (v) : RegularOn (fun t => (p t).1 *ᵥ v) D := h.reg.fst.mulVec (.const v)
    exact ((mv _).prod (mv _)).prod (mv _)
  valid t ht := hf.push (h.det t ht)
  evolution t ht := by
    simpa only [seat, GramTriple.push_mat, mul_zero, add_zero, mul_assoc] using
      ((h.cd hD ht).matMul (.const f.mat)).eqn
  reg_grad := h.reg.snd.matMul (h.reg.fst.matInv fun t ht => by rw [h.det t ht]; exact one_ne_zero)

/-!
## Sales geometry on the tilted islands

On beacon lanes (`I`, cyan in Q) we need green lights for the wave planner.
On ordinary lanes we need them for the slow planner, with a pier in P.
For both, also the use of every slope addressed by the planner: they land
well inside the lane aperture.
-/

section Lights

variable [Params]

abbrev endDay : 𝓡 := Slot.last

def rateH (d : ProbeBudget) := budget d.tier
def chirpI (d : ProbeBudget) := airI d.tier.tall

/-- Spatial directions charged on the beacons in P. -/
def bars : Set (AsymptoticVector3 → AsymptoticVector3) := range (fun i _ => asymptoticUnitVec i)

/-- I (beacon) seats. -/
def seatI (d : ProbeBudget) (x : AsymptoticVector3) :=
  seat d.launch (frameI x) (line d.Y x)

structure Runway (d : ProbeBudget) : Prop where
  days : scan ⊆ d.days
  slim : ∀ t ∈ scan, ∀ w ∈ d.clock.width t, brim d.dial.beacon⁻¹ |w|
  margins :
    Slot.phi 0.001 < low ∧ low ≤ d.high ∧ d.high < Slot.phi 0.40
  gaps :
    (rateH d)⁻¹ ≤ ‖low - Slot.phi 0.001‖ ∧
    (rateH d)⁻¹ ≤ ‖d.high - Slot.phi 0.40‖

structure Plaza (d : ProbeBudget) (land : Set AsymptoticVector3) : Prop where
  subset : land ⊆ d.era
  stable : ∀ x ∈ land, ∀ y, ‖cap d.tier.H d.tier.payZ (y - x)‖ ≤ 1 → y ∈ land

/-- Additional watch list (including costs for the indicated directions). -/
structure BeaconWatch (k : Orr.Run AsymptoticVector3)
    (ways : Set (AsymptoticVector3 → AsymptoticVector3))
    (s : AsymptoticVector3 → Seat) (cost : ℝ) : Prop where
  grad : Watch k ways (fun p => (s p.2).grad p.1) cost
  X : Watch k ways (fun p => (s p.2).X p.1) cost
  N : Watch k ways (fun p => (s p.2).N p.1) cost
  Q : Watch k ways (fun p => ((s p.2).shape p.1).Q) cost

structure StampI [Badge] (d : ProbeBudget) : Prop
    extends BeaconWatch (fastRun d landI) bars (seatI d) (rateH d) where
  runway : Runway d
  plaza : Plaza d landI
  stamp : (chirpI d).Green (fastRun d landI) d.U (seatI d) meshP (price 354) (rateH d)
  reaches : ∀ x ∈ landI, ∀ i ∈ irange 0 2,
    ∀ p ∈ ((chirpI d).atLabel x).licenses (seatI d x) i, |p / widthP| ≤ 1 / 4

abbrev scrollO (d : ProbeBudget) := flowO d.act endDay

section P

variable [RP.Calendar] [RP.Harp]

/-- For ordinary P read at the two-clearance setting (both active
on the plateaus at 0 angle). -/
def clearPath (x : AsymptoticVector3) : Path :=
  RP.world.pathF (x, 0) (RP.halo.frame 0 4)

def seatO (i : Fin 3) (x : AsymptoticVector3) :=
  seat RP.desk.launch (frameO i x) (clearPath x)

def passO (i : Slot 5) : Clearance AsymptoticVector3 where
  stroke x := RP.halo.stroke 0 i (x, 0)
  launch := RP.world.start
  ν x := RP.halo.speed 0 i.castSucc (x, 0)
  solve x := (RP.halo.isle.jar i).cup.pathSolve (x, 0)

def fanO : Fan AsymptoticVector3 where
  axis i p := ((seatO i p.2).frame p.1).d
  normal p := (clearPath p.2 p.1).1.adjugate.transpose *ᵥ asymptoticUnitVec 2
  grad p := A (clearPath p.2 p.1)

def pierO : Pier AsymptoticVector3 :=
  ⟨passO 2, passO 3, fanO, seatO, meshP, scrollO RP.desk⟩

variable [Material.Farm] [Badge] [CoupledStages.Calendar]

/-- Green lights and beacon charges of P. -/
class StampsP : Prop where
  ep : StampI (CoupledStages.desk .duo)
  rp : StampI RP.desk
  plaza : Plaza RP.desk landO
  stamp : pierO.Green (slowRun RP.desk landO) RP.desk.U (price 354) (rateH RP.desk)
  reaches (i) : ∀ x ∈ landO, ∀ b ∈ pierO.scroll.beats.keys,
    ∀ p ∈ pierO.scroll.licenses (seatO i x) b, |p / widthP| ≤ 1 / 4

end P

open FinalInsertion.InsertionBounds

variable [Material.Farm] [FinalInsertion.InsertionBounds]

abbrev scrollQ := flowQ base.act endDay

def welcomed (i : Fin 6) (b p : 𝓡) (x : AsymptoticVector3) : Prop :=
  |(p - highQ i b x) / widthQ (rateQ i b x)| ≤ 1 / 4

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Cadence.Act] [Badge]

/-- Green lights of Q; through either desk (same data). -/
class StampsQ : Prop where
  runway : Runway base
  plaza (i) : Plaza base (landQ i)
  slow (i) : scrollQ.Green (slowRun base (landQ (ord i))) base.U
    (seatQ (ord i)) meshQ (speeds 2) (rateH base)
  fast (i) : (airQ (cyan i)).Green (fastRun base (landQ (cyan i))) base.U
    (seatQ (cyan i)) meshQ (speeds 2) (rateH base)
  reaches (i) : ∀ x ∈ landQ (ord i), ∀ b ∈ scrollQ.beats.keys,
    ∀ p ∈ scrollQ.licenses (seatQ (ord i) x) b, welcomed (ord i) b p x
  reaches_fast (i) : ∀ x ∈ landQ (cyan i), ∀ b ∈ irange 0 2,
    ∀ p ∈ ((airQ (cyan i)).atLabel x).licenses (seatQ (cyan i) x) b, welcomed (cyan i) b p x

end Lights

/-!
## Payout formulas for the tilted islands

At a label on the corresponding land, on a registered aperture
with nonzero amplitude, read the slot stress before taking any means.
These statements specify its form **per unit squared amplitude**:
no need here for the weight of that aperture.
-/

abbrev Route := (𝓡 → AsymptoticMatrix3) → (𝓡 → AsymptoticMatrix3)

/-- Payout at an emission aperture with the indicated slope, per unit
squared amplitude. -/
def earnings (s : Seat) (send : Route) (α L p : 𝓡) :=
  (1 - α * p) ^ 2 • send (s.probe L p)

/-- Payout per unit squared amplitude, Q clock itself. -/
def firsts (s : Seat) (α t : 𝓡) :=
  (α ^ 2 * (s.shape t).Q) • Matrix.vecMulVec (s.X t) (s.X t)

section

variable {I : Type} [Fintype I] [DecidableEq I] {J n : ℕ} {w : World I}

/-- Return from a probe slot `slot` of an island. -/
def Returns (u : Isle w J) (slot : Slot J) (ear : Ear I n)
    (plan : Script n) (land : Fin n → Set AsymptoticVector3)
    (s : Fin n → AsymptoticVector3 → Seat) (send : AsymptoticVector3 → Route) : Prop :=
  ∀ (i a j) (x) (_ : x ∈ land i) (θ),
    ear (x, θ) (.probe i a j) → u.amp slot (x, θ) ≠ 0 →
    u.Pays slot (x, θ) u.start
      (earnings (s i x) (send x) plan.α ((plan.lane i).rate a x) (plan.mesh.slope j))

end

variable [Params] [Material.Farm] [Badge]

section P

wvariable CoupledStages.Harp RP.Harp

def sendO (x : AsymptoticVector3) : Route :=
  pierO.first.send x ∘ pierO.next.send x

class ReturnsP : Prop where
  ep : Returns CoupledStages.focus.isle 12 HearP.ie scoreI (fun _ => landI)
    (fun _ => seatI (CoupledStages.desk .duo)) (fun _ => id)
  rp : Returns RP.focus.isle 1 HearP.ir scoreI (fun _ => landI)
    (fun _ => seatI RP.desk) (fun _ => id)
  halo : Returns RP.halo.isle 5 HearP.ore scoreO (fun _ => landO) seatO sendO

end P

wvariable LaunchLabels.Address BufferedCylinder.Day Cadence.Act
  FinalInsertion.Collars FinalInsertion.InsertionBounds FinalInsertion.Harp

class ReturnsQ : Prop where
  q : Returns FinalInsertion.relay.isle 1 HearQ.q (scoreQ highQ) landQ seatQ (fun _ => id)
  clock : ∀ i x, x ∈ landQ i → ∀ θ,
    HearQ.q (x, θ) (.clock i) → FinalInsertion.relay.isle.amp 0 (x, θ) ≠ 0 →
    FinalInsertion.relay.isle.Pays 0 (x, θ) FinalInsertion.relay.isle.start
      (firsts (seatQ i x) ShearAmplifier.α)

end LeadingFrame
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes

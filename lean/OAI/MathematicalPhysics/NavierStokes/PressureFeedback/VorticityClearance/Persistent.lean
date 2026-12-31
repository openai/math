module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.StressInverse.Driver
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Sales
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Hotel

/-!
# Clearing the way for K

The remaining interfaces towards Carrier (Clear, Paper III RX):

* Two more hotel rooms foyer/annex.
* Codicil: extra solve output. Annex: both rooms ready.
* Walkway: the splice region.
* Persistent: propagation of a load.
* Coda: linear correction of the suffix.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.VorticityClearance

open Analysis.AsymptoticField MovingDomain StressInverse Cadence Set Repinning
open BufferedCylinder (Day Hall Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]

abbrev inner := yard 7.2 ∩ WindingPlacement.eraCore

abbrev foyer : Room := ⟨fore nodeV, front, inner⟩
abbrev annex : Room := ⟨J, workspace, inner⟩

abbrev tower := PortEnvironment.Era.wind

structure Roughly (L : MovingDomain.Ledger AsymptoticVector3) (Y : Vec) : Prop where
  mat : MovingDomain.Timely L (MovingDomain.frame Y) (rate 812)
  inv : MovingDomain.Timely L (fun q => (MovingDomain.frame Y q)⁻¹) (rate 812)
  strain : MovingDomain.Timely L (MovingDomain.strainY Y) (rate 812)
  curl : MovingDomain.Timely L (MovingDomain.curlY Y (MovingDomain.dot Y)) (rate 812)

section
variable [BufferedCylinder.Signal] [Cleared] [RP.BannerID] [FinalInsertion.InsertionBounds] [Return.Baseline]

abbrev here := airing 0

abbrev frontCharge (n : Vec) := emit (expose .leray foyer.S here n (ramp nodeV))
abbrev rearCharge (n : Vec) := emit (expose .leray annex.S here n Signal.shutter)

abbrev elbow := foyer.S ∩ annex.S

end

/-! ## Extra receipts of clearance -/

section
open Cleared
variable [Cleared] [RP.BannerID] [Return.Baseline]

/-- Aperture and velocity receipts to complete the upstairs bookings.
The projection claim here is not single-width. -/
class Codicil : Prop where
  tack {i} : i ≤ t2.m → ∀ t ∈ Sloop.piece i,
    Sloop.Tack RP.banner front i (fun σ => (pass σ).row i) t
  through {i} : i ≤ t2.m →
    RegularOn (fun p => (pass p.1).row i p.2)
      (univ ×ˢ (Sloop.piece i ×ˢ workspace))

  pos (σ) : Hourly (airing σ) (fun _ => Room.spotCost)
  vel (σ) : Hourly (MovingDomain.dot (airing σ)) (fun _ => Room.spotCost)
  safe (σ) : ∀ q ∈ annex.S, Safe q.1 (airing σ q)
  fresh : Fresh RP.banner (annex.book tower) airing
  trusted : annex.Trusted airing tower
  project : annex.Develops tower (annex.lamp airing)

end

/-!
## Other hotel grants

On the cleared stage (all P offsets). Two periods, with overlap.
The later period needn't clip back onto `active`.
-/

section
variable [Cleared] [BufferedCylinder.Signal] [RP.BannerID]
  [Return.Baseline] [WindingPlacement.Interlude]

class Annex : Prop where
  fore : foyer.Ready airing (ramp nodeV) ceiling
  rear : annex.Ready airing Signal.shutter tower
  keeps (σ) : foyer.Keeps (airing σ)
  trusted : annex.Trusted airing tower
  rough (σ) : Roughly (foyer.book ceiling) (airing σ)
  also (σ) : Roughly (annex.book tower) (airing σ)

  small (σ) :
    let ω := MovingDomain.curlY (airing σ) (MovingDomain.dot (airing σ))
    MovingDomain.Timely (foyer.book ceiling) ω (rate 356)⁻¹ ∧
    ∀ q ∈ foyer.S, ω q ≠ 0 → q.2 ∈ WindingPlacement.lanes true

  blue (σ) : ∀ t ∈ foyer.time, ∀ x ∈ foyer.W ∩ WindingPlacement.lanes true,
    ∀ w ∈ RP.D.width t,
    let F := fun z => Geo.bar (d₂ true nodeV t) (MovingDomain.frame (airing σ) (t + z * w, x))
    Fare F (rate 301) ∧ Fare (fun z => (F z)⁻¹) (rate 301)

end

/-!
## The K deployment across the rear entry

The two rooms overlap at the rear (first track) launch.
On foyer dates K works on all the active lanes; on annex dates
it can also be working on more of the yard.
-/

section
variable [Cleared] [FinalInsertion.InsertionBounds]

class Walkway : Prop where
  climate : table.Climate
  tier : table.tier = .K
  y : table.Y = here
  launch : table.launch = t2.start nodeV
  times : table.U = (LaunchDepth.Track.screen t2) nodeV

  cover : table.U = foyer.time ∪ annex.time
  start : t2.start nodeV ∈ foyer.time
  seam₁ : t1.launch ∈ foyer.time
  seam₂ : t1.launch ∈ annex.time
  taper : foyer.time ⊆ Iic table.taperStart

  foyer_eq {t} : t ∈ foyer.time → MovingDomain.fibre table.D t = front
  on_stage {t} : t ∈ table.U → front ⊆ MovingDomain.fibre table.D t
  on_stage_core {t} : t ∈ table.U → inner ⊆ MovingDomain.fibre table.K t
  in_yard {t} : MovingDomain.fibre table.D t ⊆ workspace

  rate {t} : t ∈ annex.time → table.z t = tower

  by_pier : foyer.time ⊆ Iic table.pier
  dial : table.dial.Sub RP.D
  fade : table.fade = SupplementaryPaths.light₂ nodeV

end

/-!
## Persistent momentum

Through the cleared stage, a particular momentum with the indicated
stress as source.

* On an initial period: true feedback dynamics, starts at zero.
  Only reporting results for the realized offset.
* On the overlapping suffix: continue from one time (the launch
  of the first track). Omitting feedback. Report through free
  offsets.
-/

section
variable [BufferedCylinder.Signal] [Cleared] [RP.BannerID] [FinalInsertion.InsertionBounds] [Return.Baseline]

/-- Cost after propagation. -/
abbrev residueCost := rate 812.3

structure Remains (S : News) (C : ℝ) (n m : Vec) (u : Film) : Prop where
  ship : table.Ship (-MovingDomain.sdivY here (S 0))

  fore : Source foyer.S foyer.K n
  zero : ∀ x ∈ front, n (t2.start nodeV, x) = 0
  law : EqOn (MovingDomain.haul here n)
    (-MovingDomain.sdivY here (S 0) + MovingDomain.swirlDrive here (light foyer.S here n)) foyer.S
  timely : MovingDomain.Timely (foyer.book ceiling) (light foyer.S here n) (residueCost * C)

  rear : Source annex.S annex.K m
  same : ∀ x ∈ front, m (t1.launch, x) = n (t1.launch, x)
  stopped : EqOn (MovingDomain.haul here m) (-MovingDomain.sdivY here (S 0)) annex.S
  light : EqOn (u 0) (light annex.S here m) annex.S
  fresh : Fresh RP.banner (annex.book tower) u
  cost (σ) : MovingDomain.Timely (annex.book tower) (u σ) (residueCost * C)

  cash : Cash RP.D (frontCharge n + rearCharge m) (residueCost * C)

class Persistent : Prop where
  persists {S C} : 0 < C → Report S C → ∃ n m u, Remains S C n m u

  /-- Auxiliary uniqueness on the overlap (in its narrower workspace). -/
  quits {n} : Source elbow foyer.K n →
    EqOn (MovingDomain.haul here n) (MovingDomain.swirlDrive here (light elbow here n)) elbow →
    (∀ x ∈ front, n (t1.launch, x) = 0) →
    EqOn n 0 elbow

end

/-!
## Affine suffix solve

Given a velocity perturbation u (in the application, projection
of a persistent momentum), solve the tangent equation with launch
and boundary corrections on the suffix. Output includes a family
of replays to read off entrance and bills.
-/

section
variable [BufferedCylinder.Signal] [Cleared] [RP.BannerID] [Return.Baseline]
variable [ReferenceMotion.Plate] [WindingPlacement.Interlude]
  [Base] [VorticityPreparation.LaunchDepth.Cabinet]

abbrev codaCost := rate 812.6

/-- Equation uses linearized *position* η. Its made velocity is
stir η. -/
structure Ending (u : Vec) (b : Bill) (C : ℝ)
    (x : Pack) (p : AsymptoticVector3 → 𝓡) (η : Vec) : Prop where
  fee : Fee RP.D x (codaCost * C) (codaCost * C) (codaCost * C)
  pin : Pin RP.D x
  pinned : (Cleared.x + x).Pinned
  launch : Seal p (codaCost * C)
  core : Function.support p ⊆ sparkCore
  reg : RegularOn η annex.S
  eqn : EqOn (stir here η)
    (light annex.S here (rub here η (vertical p)) + greedy here x + u) annex.S
  price : MovingDomain.LineExtensionBound (print tower) (stir here η) (codaCost * C)

  replay : ∃ (a : 𝓡) (P : 𝓡 → Pass) (k e : Bill),
    ‖a‖ = rate 812.5 * C ∧
    Pass.Plot P ∧ P 0 = Cleared.pass 0 ∧
    (∀ z, ‖z‖ < 1 → (P z).π = Cleared.launch 0 + (z / a) • p) ∧
    (∀ y ∈ front, η (t1.launch, y) =
      a • deriv (fun z => (P z).fast nodeV (t1.launch, y)) 0) ∧
    AnalyticBall.HasSlope (fun z => (P z).next) k ∧
    Cash RP.D e (rate 814 * C ^ 2) ∧
    request x = b + rearCharge (rub here η (vertical p)) +
      a • k + ((P a).prev - (P 0).prev) + e

class Coda : Prop where
  solve {C b u} :
    0 < C → C ≤ (rate 815)⁻¹ →
    Cash RP.D b (residueCost * C) →
    Fresh RP.banner (annex.book tower) u →
    (∀ σ, MovingDomain.Timely (annex.book tower) (u σ) (residueCost * C)) →
    ∃ x p η, Ending (u 0) b C x p η

end

end PressureFeedback.VorticityClearance

end

end OAI.MathematicalPhysics.NavierStokes

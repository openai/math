module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Setup
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.WaveStackInsertion


open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback

open Analysis.AsymptoticField Cadence MovingDomain Set Repinning StressInverse
open BufferedCylinder (Day Hall Signal)
open scoped FastCol Matrix Matrix.Norms.Elementwise

namespace RP
open PortEnvironment.Launch (Strip)

variable [Scale] [p : Params]

/-- Working vertical envelope for the low return in Spill. -/
abbrev low := Real.exp (p.B 455)

abbrev rough := Real.exp (0.9 * p.B 800)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

/-- Day from deployment, track 1. -/
abbrev J := LaunchDepth.Track.screen t1 0

/-- Comparison day from launch at nodeStar of track 1 (not to
be confused with nodeV of track 2). -/
abbrev V := LaunchDepth.Track.screen t1 nodeStar

abbrev D := Strip.dial

variable [Material.Farm]

abbrev space (U : Set 𝓡) := U ×ˢ yard 8

/-- Cartesian label caps and sharp time widths. -/
def card (U : Set 𝓡) (z : ℝ) : MovingDomain.Ledger AsymptoticVector3 where
  clock := D.clock.restrict U
  cap _ := StressInverse.cap Tier.P.H z
  dom := space U

/-- Emission used in matching velocity perturbations. -/
def fade [BufferedCylinder.Signal] (Y v : Vec) : TwoRegionControl.Wind :=
  fun t y => Signal.shutter t • MovingDomain.glow (space J) Y v (t, y)

end RP

namespace VorticityClearance

open NonlinearStack
open PolarPhase (KP)

/-! ## Incumbent -/

section

variable [Scale]

abbrev Schedule := Banner KP 5
abbrev Pitch := Yaw KP
abbrev Film := Reel KP AsymptoticVector3
abbrev Mint := Field KP 𝓡

/-- Input EP trajectory, through offsets. -/
structure Edition [Params] where
  Y : Film
  mint : Mint
  x : Pack

namespace Spill.Day

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E]
  [NormedSpace 𝓡 E] [RP.BannerID]

/-- Like Fresh, on the incumbent banner, with an explicit price. -/
structure Priced (L : MovingDomain.Ledger AsymptoticVector3) (f : Reel KP E) (A : ℝ) : Prop where
  tag : RP.banner.Tag L.dom (roll RP.banner f)
  loan : MovingDomain.LineExtensionBound (Ledger.turn L RP.banner.da) (roll RP.banner f) A

lemma Priced.fresh {L} {f : Reel KP E} {A} (h : Priced L f A) : Fresh RP.banner L f :=
  ⟨h.tag, A, h.loan⟩

end Spill.Day

variable [p : Params] [Material.Farm]

/-- Pre-seal **before** the split cutoff. -/
structure Coin [ReferenceMotion.Plate] (b : Schedule) (m : Mint) (A : ℝ) : Prop where
  reg (σ) : Regular (m σ)
  jet (σ x) : JetBound (WindingPlacement.window waxX⁻¹ waxX⁻¹) (m σ) x A
  inside (σ) : Function.support (m σ) ⊆ PortEnvironment.shelf
  curl (σ) : Function.support (ccurl univ (vertical (m σ))) ⊆ yard 6.28
  good : Good b (yard 8) waxX m

/-- P banner compatibility. -/
structure Warrant (b : Schedule) : Prop extends Ticket b where
  width : b.W = yard 8
  yaw (i) : ‖b.da i‖ = angularRate
  cap (j) : ‖b.dx j‖ = if j = 2 then rate 440 else H

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]

abbrev J := RP.J
/-- Depth profile of this day. Nonincreasing; starts at exponent
`0.29` (in powers of κ), ends at exponent `0`. -/
abbrev depthProfile := d₁ 0

namespace Edition

variable (e : Edition)

/-- Genuine powered Euler and resident pack needed **on this day**. -/
structure Incumbent [LaunchLabels.Address] [Base]
    [BufferedCylinder.Signal] [Return.Baseline] : Prop where
  run (σ) : SupplementaryPaths.LaunchedMotion J (yard 8) (yard 7) t1.launch
    (WindingPlacement.gate₁ 0) (e.mint σ) (e.Y σ) e.x.ambient 0
  resident : Resident RP.D e.x (RP.fade (e.Y 0) (MovingDomain.dot (e.Y 0)))

end Edition

/-!
### Kinematics sought from EP

We don't try for optimal prices. But sharp temporal windows (on the
incumbency day) matter even for the right inverse.
-/

/-- The vertical rate for inherited (angle variables still independent)
regularity. -/
abbrev band (t : 𝓡) : ℝ := rate 454 * depthProfile t ^ 3

def journal : MovingDomain.Ledger AsymptoticVector3 where
  clock := RP.D.clock.restrict J
  cap t := cap H (band t)
  dom := RP.space J

section

variable {E : Type} {E₀ : ℕ → Type} [Model E E₀] [NormedAddCommGroup E] [NormedSpace 𝓡 E]

/-- Variable temporal price on a cylindrical domain. -/
def Appraised (c : MovingDomain.Clock) (W : Set AsymptoticVector3) (f : ST → E) (a : 𝓡 → ℝ) : Prop :=
  ∀ t ∈ c.dom, ∀ x ∈ W, ∀ w ∈ c.width t,
    Fare (fun s => f (t + s * w, x)) (a t)

/-- Valuation paid on all temporal windows of J. -/
abbrev Hourly : (ST → E) → (𝓡 → ℝ) → Prop :=
  Appraised journal.clock (yard 8)

end

/-- The pointwise normal rates for a frame column. -/
def lengthOf (i : Fin 3) (t : 𝓡) := if i = 2 then depthProfile t ^ 2 else (depthProfile t)⁻¹

/-- Per-section geometry input for clearance. -/
structure LegacyAt [Return.Baseline] (Y : Vec) : Prop where
  safe : ∀ t ∈ J, ∀ x ∈ yard 8, Repinning.Safe t (Y (t, x))
  pos : Hourly Y (fun _ => rate 351)
  vel : Hourly (MovingDomain.dot Y) (fun _ => rate 351)
  adj (i) : Hourly (fun q => (MovingDomain.frame Y q).col i) (fun t => rate 364 * lengthOf i t)
  adjVel (i) :
    Hourly (fun q => (MovingDomain.frame (MovingDomain.dot Y) q).col i)
      (fun t => rate 364 * lengthOf i t)
  curl : Hourly (MovingDomain.curlY Y (MovingDomain.dot Y)) (fun t => rate 355 / depthProfile t)
  prop : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ∀ x ∈ yard 8,
    ‖MovingDomain.frame Y (t, x) * (MovingDomain.frame Y (s, x))⁻¹‖ ≤
      rate 355 * depthProfile s / depthProfile t
  relative : ∀ t ∈ J, ∀ x ∈ yard 8, ∀ w ∈ RP.D.width t,
    Fare (fun z => MovingDomain.frame Y (t + z * w, x) * (MovingDomain.frame Y (t, x))⁻¹) (rate 355)
  pairs : ∀ t ∈ J, ∀ x ∈ yard 8, ∀ y ∈ yard 8, ∀ w ∈ RP.D.width t,
    MovingDomain.Keel (fun s => Y (t + s * w, x) - Y (t + s * w, y))

/-- Across sections: regularity, through slices simultaneous displacement
criterion, and oscillation at the slot in question. -/
structure Legacy [Return.Baseline] (b : Schedule) (Y : Film) : Prop where
  each (σ) : LegacyAt (Y σ)
  fresh : Fresh b journal Y
  move {t x y σ τ} :
    t ∈ J → x ∈ yard 8 → y ∈ yard 8 →
    y - x ∈ step (waxX * depthProfile t ^ 3) →
    turned ((b.theta y + τ) - (b.theta x + σ)) →
      ‖Y τ (t, y) - Y σ (t, x)‖ ≤ (rate 390 * depthProfile t)⁻¹ ∧
      ‖MovingDomain.frame (Y τ) (t, y) * (MovingDomain.frame (Y σ) (t, x))⁻¹‖ ≤ 1
  oscillation : ∀ t ∈ J, ∀ x ∈ yard 8, ∀ i σ τ, (∀ k, b.slot k < i → σ k = τ k) →
    ‖Y σ (t, x) - Y τ (t, x)‖ ≤ length b i * rate 468 / depthProfile t

end

section
open Playbill

variable [Scale] [Params]

def incumbent [FinalID] [CoupledStages.StageGeometry] : Edition where
  Y σ := FinalID.f.yP σ 0
  mint := FinalID.f.mint
  x := FinalID.f.x

variable [BufferedCylinder.Day] [BufferedCylinder.Hall]
  [Material.Farm] [LaunchLabels.Address]
variable [ReferenceMotion.Plate] [BufferedCylinder.Signal] [Repinning.Base] [Return.Baseline]
variable [FinalID] [CoupledStages.StageGeometry] [RP.BannerID]

/-- Accepted on input to clearance, without yet requiring a linear lift. -/
class Accepted : Prop where
  warrant : Warrant RP.banner
  owner : incumbent.Incumbent
  coin : Coin RP.banner incumbent.mint (rate 488)
  legacy : Legacy RP.banner incumbent.Y
  /-- Physical velocity Jacobian; paid after freeing angles. -/
  jacobian : Spill.Day.Priced (RP.card J RP.rough)
    (fun σ => MovingDomain.strainY (incumbent.Y σ)) (rate 466)

end

/-! ## After clearance: graph warp

We record the warp in split coordinates:

  new position at M(x) = incumbent position at B(x),

where M moves horizontally, B vertically. Finer size for B than
for M. The latter can have large vertical derivative; this is well
suited to the purely horizontal label curl.
-/

section
variable [Scale] [p : Params]

/-- Rate κ^x (in valuation). -/
abbrev carat (x : ℝ) := Real.exp (x * p.B 800)
abbrev slim := carat 1.2

variable [Material.Farm] [BufferedCylinder.Day] [BufferedCylinder.Hall]

/-- Ledger after taking the angle section.
Vertical clearance is specified in valuation. -/
def print (Z : ℝ) : MovingDomain.Ledger AsymptoticVector3 where
  clock := RP.D.clock.restrict J
  cap _ := cap waxX Z
  dom := RP.space J

end

section
open Cleared

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act]
variable [Material.Farm] [LaunchLabels.Address]
variable [Playbill.FinalID] [CoupledStages.StageGeometry] [Motif] [Cleared]

namespace Wake

abbrev fee := carat (-0.009)

/-- A change of labels, priced departure from identity. -/
structure Shift (u : AsymptoticVector3 → AsymptoticVector3) (A : ℝ) : Prop where
  reg : RegularOn u (yard 8)
  maps : MapsTo u (yard 8) (yard 8)
  jet : ∀ x ∈ yard 8, JetBound (lineDirs slim) (u - id) x A

/-- The graph warp. Here M goes stage to material labels, B goes
stage to incumbent labels. -/
structure Fly (old Y : Vec) (t : 𝓡) (M N B : AsymptoticVector3 → AsymptoticVector3) : Prop where
  material : Shift M fee
  inv : InvOn N M (yard 8) (yard 8)
  undo : Shift N fee
  before : Shift B (fee / depthProfile t ^ 3)
  horizontal : ∀ x ∈ yard 8, M x 2 = x 2
  vertical : ∀ x ∈ yard 8, ∀ i, i ≠ 2 → B x i = x i
  position : ∀ x ∈ yard 8, Y (t, M x) = old (t, B x)
  entry : t = t1.launch → ∀ x ∈ yard 8,
    ‖M x - x‖ ≤ rate 494 / depthProfile t ∧
    ‖B x - x‖ ≤ rate 494 / depthProfile t ^ 4 ∧
    ‖dirDerivWithin univ (asymptoticUnitVec 2) M x‖ ≤ carat 0.737

/-- Movement receipt on J. -/
structure Bill (old Y : Vec) : Prop where
  filed : MovingDomain.HasLineExtensionBound (print slim) Y
  change : Hourly (Y - old) (fun t => fee / depthProfile t)
  velocity : Hourly (MovingDomain.dot Y - MovingDomain.dot old) (fun t => fee / depthProfile t)
  stage : ∀ t ∈ J, ∃ M N B, Fly old Y t M N B

end Wake

/-- In addition to `Cleared` with its internal consistency (`Bonded`),
the new stage carries the warp and the edited launch. -/
class Warped : Prop where
  paper : (print slim).OK
  pages (σ) : MovingDomain.HasLineExtensionBound (print slim) (incumbent.Y σ)
  bill (σ) : Wake.Bill (incumbent.Y σ) (tail σ)
  spin (σ x) :
    ‖ccurl univ (vertical (Cleared.launch σ)) x -
       rhythm x • ccurl univ (vertical (incumbent.mint σ)) x‖ ≤ carat (-0.009)

end

/-! ## After clearance: free angles

Expose the restored comparison trajectory on the **active** lanes at
P pitch, including sharp temporal width; use its launch (`nodeV`).
-/

variable [Scale] [Params] [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [Material.Farm] [LaunchLabels.Address]

section
open Cleared

/-- Curtain in sectors: active workspace throughout. -/
abbrev curtain := LaunchDepth.Track.screen t2 nodeV ×ˢ front

/-- Vertical rate to present prior to K. -/
abbrev ceiling := R₂ nodeV ^ 4

def stage : MovingDomain.Ledger AsymptoticVector3 where
  clock := RP.D.clock.restrict (LaunchDepth.Track.screen t2 nodeV)
  cap _ := cap H ceiling
  dom := curtain

variable [RP.BannerID] [Cleared]

abbrev airing : Film := fun σ => Cleared.Y σ nodeV

abbrev theater := Ledger.turn stage RP.banner.da

/-- Aperture conclusions (include the trajectory and velocity themselves,
as well as the frame, even where not needed as separate outputs). -/
class Display : Prop where
  ok : stage.OK
  turned : theater.OK
  fresh : Fresh RP.banner stage airing
  dot : Fresh RP.banner stage (fun σ => MovingDomain.dot (airing σ))
  frame : Fresh RP.banner stage (fun σ => MovingDomain.frame (airing σ))
  rate : Fresh RP.banner stage (fun σ => MovingDomain.frame (MovingDomain.dot (airing σ)))

end

/-!
## Clearance affine solve

Output to K.

* Given a rough stress carried on P angles in the active sectors,
  and an external bill.
* Issue a velocity and launch which actually pay the stress at the
  working section: more precisely, satisfy the linearized equations
  with that stress. Full receipt identity, even including the
  correction for earlier launch paths. The latter correction can be
  compared directly against the **finite** change in earnings on
  those paths; we therefore include an error with quadratic pricing.
* Even exact repinning for the sum (we don't treat this part
  of the problem as affine).
-/

variable [FinalInsertion.InsertionBounds]

abbrev table := FinalInsertion.desk true

/-- Before setting the section, zero continuation to all labels.
Thus working support in a fixed yard. -/
abbrev News := Pitch → Stress

structure Report [RP.BannerID] (S : News) (C : ℝ) : Prop where
  price : Spill.Day.Priced stage S C
  inside (σ) : ∀ t ∈ (LaunchDepth.Track.screen t2) nodeV, ∀ x : AsymptoticVector3, S σ (t, x) ≠ 0 →
    x ∈ yard 7.2 ∩ WindingPlacement.eraCore
  actual : MovingDomain.LineExtensionBound table.L (S 0) C
  starry : table.Starry (S 0)

variable [Return.Baseline] [Base] [ReferenceMotion.Plate] [Cleared]
variable [BufferedCylinder.Signal] [WindingPlacement.Interlude]
  [VorticityPreparation.LaunchDepth.Cabinet]

/-- The issued pose. Bills and pack increments priced through
the **broader** (Strip) widths. -/
structure Carried (S : Stress) (b : Bill) (C : ℝ) (x : Pose) : Prop where
  valid : table.Valid x
  alpha : x.α = 0
  price : MovingDomain.LineExtensionBound table.L x.v (rate 813 * C)
  starry : table.Starry x.v
  launch : Seal x.p (rate 813 * C)
  /-- Additional localization of the launch itself (not just its curl). -/
  core : Function.support x.p ⊆ sparkCore
  fee : Fee RP.D x.b (rate 813 * C) (rate 813 * C) (rate 813 * C)
  pinned : (Cleared.x + x.b).Pinned
  replay : ∃ u : Pass, u.Valid ∧ u.π = Cleared.launch 0 + x.p ∧
    ∃ e : Bill, Cash RP.D e (rate 814 * C ^ 2) ∧
    table.ρ x = table.read 0 0
      (x.b.r, b + (u.prev - (Cleared.pass 0).prev) + e) + table.stress S

class Carrier [RP.BannerID] : Prop where
  carry {C : ℝ} {S b} : 0 < C → C ≤ (rate 815)⁻¹ →
    Report S C → Cash RP.D b C → ∃ x, Carried (S 0) b C x

end VorticityClearance
end PressureFeedback

end

end OAI.MathematicalPhysics.NavierStokes

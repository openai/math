module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.Seed
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Scores
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VolleyCalendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Playbill.Semiplay
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.HarpQ

/-!
# The registration test on tilted layers

Part of issuing the four-cue script in Paper III §§RP.d, RQ.d.
Here are the static requirements that provide the tilt rules of the
leading deformation. They do not yet refer to the successive deformations
at all.

* `RegistrationParameters`: entries fixed in advance; includes lane frames, script, normalization
  and where a lane can be called. `rigI` for isolated slots in P scheduling,
  `rigO` for ordinary slots in P scheduling, `rigQ` for Q.
* For an actual epoch (Banner), at each occupied slot we have Booth data.
  `Grip` against a rig is a test at each site (label and angles), and
  across pairs of sites. There is a tag where buffer is one, identifying
  the chart, and if applicable the beat or slope index. Even there, the
  earlier slots must be activated with plateau strength. Across a pair at
  the caps, we need stability (if tag here, on mask, then same
  tag there) and small strength variation for strong slots (with the
  vertical width test); we don't need simultaneous activation.
* Booth issuance and the conditions of the slot theorem independent of tilt
  are handled separately.

`RegistrationParameters` is for the localized islands (slots with cues; no account between
islands here).

Finally we set out registration for P and Q and their inputs
(`Lamp` prices, P clearance signals, Q peak estimates).
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.LeadingFrame

open Analysis.AsymptoticField Set ApertureScript
open scoped FastCol Matrix Matrix.Norms.Elementwise

section

open Matrix NonlinearStack

variable [Scale]

/-! ## Registration test

Both clearance modes in P:

If the pulled vorticity is horizontal and we have a polar basis,
it's the sum of the (D) and (-R) axes with coefficients
`-clapper` and `-clinker`.

Here `clapper` is the main cancellation signal. The `clinker`
cancels the transverse remainder.

Matrices on aperture planes represent the skew form. On first clearance,
the main-axis summand needn't be included (plane contains it), but
the residual summand is included.
-/

open PolarPhase.Polar in
def clapper (x w : AsymptoticVector3) := -(dφ x ⬝ᵥ w)

open PolarPhase.Polar in
def clinker (x w : AsymptoticVector3) := dr x ⬝ᵥ w

/-- Skew residue on the first clearance. -/
def tinySkew (x w : AsymptoticVector3) :
    AsymptoticMatrix3 := crossHat (clinker x w • PolarPhase.Polar.R x)

/-- Fixed stage/room data. `source` chooses **pair contrast** and **probe**
price; for these the EP/RP distinction doesn't matter. -/
structure RegistrationParameters (n : ℕ) where
  source : Source
  score : Script n
  lane : Fin n → AsymptoticVector3 → GramTriple
  /-- Frequency multiple in a strong slot: `factor * f.ky`. -/
  factor : 𝓡
  /-- Weighting the launch derivative to strength. -/
  gain : 𝓡
  /-- Label restriction on each lane. -/
  zone : Fin n → Set AsymptoticVector3
  /-- Label restriction even at clearance tags. -/
  shore : Set AsymptoticVector3

/-- Slope offset for an ordinary P lane. -/
lemma Carve.norm_index (i : Fin 3) : ‖(-(i.val : 𝓡))‖ ≤ 1 :=
  (norm_neg _).trans_le (IsUltrametricDist.norm_natCast_le_one _ _)

variable [Params]

section
open Material BufferedCylinder Cadence

def rigI [Badge] [Farm] : RegistrationParameters 1 where
  source := .ghost
  score := scoreI
  lane _ := frameI
  factor := 1
  gain := PolarPhase.P.α
  zone _ := landI
  shore := shoreI

def rigO [Farm] : RegistrationParameters 3 where
  source := .ghost
  score := scoreO
  lane := frameO
  factor := 1
  gain := PolarPhase.P.α
  zone _ := univ
  shore := shoreO

def rigQ [LaunchLabels.Address] [Day] [Act] [Farm] [Badge] [FinalInsertion.Collars]
    (peak : Fin 6 → 𝓡 → AsymptoticVector3 → 𝓡) : RegistrationParameters 6 where
  source := .clear
  score := scoreQ peak
  lane i _ := frameQ i
  factor := -ShearAmplifier.α⁻¹
  gain := -1
  zone := landQ
  shore := shoreQ

end

/-- Tag test at sites. -/
abbrev Ear (I : Type) (n : ℕ) := Banner.Z I → Tag n → Prop

/-- Probe allowance (on angular derivative before dial turn, `Booth.dv`). -/
def Source.probePrice : Source → ℝ
  | .base | .ghost => (price 362.05)⁻¹
  | .clear => (price 806)⁻¹

namespace RegistrationParameters
variable {n : ℕ} (r : RegistrationParameters n)

abbrev Uses := Cue.Use r.score.rinse

/-- Chart frame of each lane at each label. -/
def chart (t : Tag n) : AsymptoticVector3 → GramTriple :=
  match t with
  | .one => frameO 0
  | .two => frameO 1
  | .clock i | .probe i .. => r.lane i

def probeK (p : 𝓡) (f : GramTriple) := f.kx + p • f.ky

/-- Chart covector. -/
def freq (t : Tag n) (x : AsymptoticVector3) : AsymptoticVector3 :=
  match t with
  | .probe _ _ j => probeK (r.score.mesh.slope j) (r.chart t x)
  | _ => r.factor • (r.chart t x).ky

variable {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
variable (b : Banner I J) (bo : Cue → Booth I)
variable (w : Banner.Z I → AsymptoticVector3) (ear : Ear I n)

abbrev onAir (q : Cue) := b.Active (b.slot (bo q).tick)

/-- Strength in a strong slot. -/
def signal (q : Cue) (z : Banner.Z I) := r.gain * (bo q).dv z

structure First (z : Banner.Z I) : Prop where
  active : onAir b bo .one z
  plateau : r.signal bo .one z = clapper z.1 (w z)

structure Both (z : Banner.Z I) : Prop where
  first : r.First b bo w z
  active : onAir b bo .two z
  plateau : r.signal bo .two z = clinker z.1 (w z)

structure Probe (z : Banner.Z I) (i : Fin n) (a j : 𝓡) : Prop where
  beat : a ∈ (r.score.lane i).keys
  index : j ∈ r.score.mesh.keys
  slope :
    let lane := r.score.lane i
    |(r.score.mesh.slope j - lane.peak a z.1) / lane.width a z.1| < 1
  active : onAir b bo .clock z
  same : ear z (.clock i)
  plateau : r.signal bo .clock z = (r.score.lane i).rate a z.1

def wedge (q : Cue) (z : Banner.Z I) :=
  if q = .one then tinySkew z.1 (w z) else 0

/-- Interpretation at one site; the aperture of a later slot requires the
earlier ones to have achieved exact clearance or beat rate already. -/
structure Here (z : Banner.Z I) : Prop where
  hears (q) : r.Uses q → (bo q).buffer z = 1 → ∃ t, t.cue = q ∧ ear z t
  unique {t t'} : ear z t → ear z t' → t.cue = t'.cue → t = t'
  used {t} : ear z t → r.Uses t.cue
  k {t} : ear z t → (bo t.cue).k z = r.freq t z.1
  shore {t} : ear z t → z.1 ∈ r.shore
  skew (q) : r.Uses q → (bo q).small z = wedge w q z
  quiet (q) : r.Uses q → ¬ onAir b bo q z → (bo q).dv z = 0
  clearance : r.score.rinse →
    ‖r.signal bo .one z‖ ≤ price 330.2 ∧ ‖r.signal bo .two z‖ ≤ price 330.2
  two : ear z .two → r.First b bo w z
  clock {i} : ear z (.clock i) →
    z.1 ∈ r.zone i ∧ (r.score.rinse → r.Both b bo w z) ∧
    ∃ a ∈ (r.score.lane i).keys, |r.signal bo .clock z| ≤ |(r.score.lane i).rate a z.1|
  probe {i a j} : ear z (.probe i a j) → r.Probe b bo ear z i a j
  price : ‖(bo .probe).dv z‖ ≤ r.source.probePrice

/-- Static conditions on the slots. `v` is the vertical width for
the strength variation test. -/
structure Grip (v : ℝ) : Prop where
  here {z} : z ∈ b.S → r.Here b bo w ear z
  expand {z z'} : z ∈ b.S → z' ∈ b.S → ‖b.cap (z' - z)‖ < 1 →
    ∀ {t}, ear z t → (bo t.cue).mask z ≠ 0 → ear z' t
  pair {z z'} : z ∈ b.S → z' ∈ b.S →
    ‖b.cap (z' - z)‖ < 1 → ‖z'.1 2 - z.1 2‖ < v →
    ∀ q, r.Uses q → q ≠ .probe →
    ‖r.signal bo q z' - r.signal bo q z‖ ≤ r.source.contrast

end RegistrationParameters

/-- Accessible clearance settings; only needed on RP with clearance. -/
def Accessible [Material.Farm]
    {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
    (b : Banner I J) (bo : Cue → Booth I) (w : Banner.Z I → AsymptoticVector3) : Prop :=
  ∀ x ∈ landO, x ∈ b.W → rigO.Both b bo w (x,0)

end

/-!
## Lamp calibration

Preparatory scale and script facts for Paper III §§RP, RQ.
Cost of reference lengths on old label caps, speed menu, regions and
slope grids. No deployed fields or aperture gates here.
-/

section

open Orr Material
open Real (exp)

section

variable [Scale] [p : Params] [Farm]

abbrev broad : Set AsymptoticVector3 := {v | ‖v‖ ≤ (price 300)⁻¹}

/-- Positive length field, with cheap reciprocal too. -/
structure LampCost (f : AsymptoticVector3 → 𝓡) : Prop where
  reg : RegularOn f (yard 8)
  pos : ∀ x ∈ yard 8, 0 < f x
  fees : ∀ x ∈ yard 8,
    JetBound broad f x (price 300) ∧ JetBound broad (fun y => (f y)⁻¹) x (price 300)

/-- Spatial variation of one lane's rate menu, on old broad caps. -/
structure Menu (top : 𝓡) (f : 𝓡 → AsymptoticVector3 → 𝓡) (c : ℝ) : Prop where
  last : 0 ≤ top ∧ top ∈ cInt ∧ ‖top‖ ≤ 1
  ni : NearlyInternalOn (Function.uncurry f) (irange 0 top ×ˢ yard 8)
  reg : ∀ a ∈ irange 0 top, RegularOn (f a) (yard 8)
  fees : ∀ a ∈ irange 0 top, ∀ x ∈ yard 8,
    ‖f a x‖ ∈ Icc 1 c ∧
    JetBound broad (f a) x c ∧ JetBound broad (fun y => (f a y)⁻¹) x 1

abbrev LaneMenu (a : Lane) := Menu a.top a.rate

structure Bright (χ : AsymptoticVector3 → 𝓡) : Prop where
  region : OpenRep (bright χ)
  stable {x y} : x ∈ bright χ → y - x ∈ broad → y ∈ bright χ
  nz {x} : x ∈ bright χ → χ x ≠ 0

structure GridCost (m : Mesh) (α : 𝓡) (J d : ℝ) : Prop where
  edge : 1 ≤ m.J
  whole : m.J ∈ cInt
  norm : ‖m.J‖ = J
  step : 0 < m.step
  width : ‖m.step‖ = d
  max : ∀ j ∈ m.keys, ‖m.slope j‖ ≤ J * d
  tilt : ∀ j ∈ m.keys, ‖α * m.slope j‖ < 1

abbrev ki (a : ℝ) := exp (a * p.B 800)
abbrev speeds (a : ℝ) := exp (a * p.B 700)
abbrev piScale (a : ℝ) := exp (a * p.B 360)

/-- Simple script prices, before scheduling any apertures. -/
class Lamp [Badge] : Prop where
  gloss {r χ} : Beacon.Station r χ → Bright χ
  landI : landI ⊆ shoreI
  cyan : bright chiQ ⊆ yard 6.44 \ yard 6.42
  bulbQ (i) : LampCost (bulbQ i)
  menuI (i) : LaneMenu (scoreI.lane i) (price 353.1)
  menuO (i) : LaneMenu (scoreO.lane i) (price 348)
  menuQ (i) : Menu (topQ i) (rateQ i) (speeds 1.091)
  menuOrd (i) : Menu (topQ (ord i)) (rateQ (ord i)) (speeds 1.076)
  gridP : GridCost meshP PolarPhase.P.α (piScale 2.24) (piScale (-0.02))
  gridQ : GridCost meshQ ShearAmplifier.α (ki 0.85) (ki (-0.02))
  epsP : 0 < εP ∧ ‖εP‖ = exp (-4 * p.B 362.1)
  epsQ : 0 < εQ ∧ ‖εQ‖ = (price 807)⁻¹

end

open HarmonicTransfer

variable [Scale] [p : Params] [Farm] [BufferedCylinder.Day] [LaunchLabels.Address]

theorem Kindle.norm_axis [Cadence.Act] [FinalInsertion.StationLaw] (i) : ‖(frameQ i).d‖ = 1 := by
  change ‖O2.spin (inj2 (station i).e)‖ = 1
  rw [O2.norm_spin, hor_inj2]
  exact FinalInsertion.StationLaw.norm _

end

/-!
## P-island registration

Calls are registered at the same P slots in both combined
and separate campaigns. These are requests to the supplier
of the booths; first we promise the tuning signals for clearance
(`Forks`).
-/

section

open NonlinearStack
open Material (Farm)

variable [Scale] [Params]

/-! ### Clearance inputs -/

abbrev hammer {I : Type} (w : Banner.Z I → AsymptoticVector3) : Knurl I :=
  fun z => clapper z.1 (w z)

abbrev chisel {I : Type} (w : Banner.Z I → AsymptoticVector3) : Knurl I :=
  fun z => clinker z.1 (w z)

/-- Supplies the data slots for both clearances, starting at `start`. -/
structure Tuning {I : Type} [Fintype I] [DecidableEq I] {J : ℕ}
    (b : Banner I J) (start : Slot J) (w : Banner.Z I → AsymptoticVector3) (v : ℝ) : Prop where
  first (i) : start ≤ i → b.Ratchet i (hammer w)
  second (i) : start ≤ i → b.Ratchet i (chisel w)
  tiny (i) : start ≤ i → ∀ j j', b.Ratchet i (fun z => tinySkew z.1 (w z) j j')
  price : ∀ z ∈ b.S,
    ‖hammer w z‖ ≤ price 330.2 ∧ ‖chisel w z‖ ≤ price 330.2
  skew : ∀ z ∈ b.S, ‖tinySkew z.1 (w z)‖ ≤ (LeadingFrame.price 364.9)⁻¹
  block : ∀ z ∈ b.S, ∀ j j', j ≠ 2 → j' ≠ 2 →
    tinySkew z.1 (w z) j j' = 0
  pair : ∀ z ∈ b.S, ∀ z' ∈ b.S, ‖b.cap (z-z')‖ < 1 → ‖z.1 2 - z'.1 2‖ < v →
    ‖hammer w z - hammer w z'‖ ≤ (LeadingFrame.price 363)⁻¹ ∧
    ‖chisel w z - chisel w z'‖ ≤ (LeadingFrame.price 363)⁻¹

variable [Playbill.GhostID] [CoupledStages.StageGeometry] [RP.BannerID]

open Playbill.GhostID

/-- Tuning signals in the ordinary island use the Ghost spin.
In particular `g.spinP` is literally `g.spin` after yaw. -/
class Forks : Prop where
  ep : Tuning CoupledStages.banner 11 g.spin (price 423)⁻¹
  rp : Tuning RP.banner 0 g.spinP (price 440)⁻¹

/-! ### Cue registration -/

/-- P focus island slot. -/
def pitchI : Cue → Slot 5
  | .probe => 1
  | _ => 0

/-- P halo island slot. -/
def pitchO : Cue → Slot 5
  | .one => 2
  | .two => 3
  | .clock => 4
  | .probe => 5

variable [CoupledStages.Calendar] [RP.Calendar] [CoupledStages.Harp] [RP.Harp]

abbrev boIE := CoupledStages.focus.booth ∘ PolarPhase.embP ∘ pitchI
abbrev boOE := CoupledStages.halo.booth ∘ PolarPhase.embP ∘ pitchO
abbrev boIR := RP.focus.booth ∘ pitchI
abbrev boOR := RP.halo.booth ∘ pitchO

variable [Material.Farm] [Badge]

/- The assigned tags at each site in each P island. -/
def HearP.ie : Ear PolarPhase.K 1 := scoreI.heard (pad angI)
def HearP.oe : Ear PolarPhase.K 3 := scoreO.heard (pad angO)
def HearP.ir : Ear PolarPhase.KP 1 := scoreI.heard angI
def HearP.ore : Ear PolarPhase.KP 3 := scoreO.heard angO

/-- P static registration, for both chamber pairs. -/
class RungP : Prop where
  ie : rigI.Grip CoupledStages.banner boIE 0 HearP.ie (price 423)⁻¹
  oe : rigO.Grip CoupledStages.banner boOE g.spin HearP.oe (price 423)⁻¹
  ir : rigI.Grip RP.banner boIR 0 HearP.ir (price 440)⁻¹
  ore : rigO.Grip RP.banner boOR g.spinP HearP.ore (price 440)⁻¹
  accessible : Accessible RP.banner boOR g.spinP
  tickI (q) : (boIR q).tick = .main (pitchI q)
  tickO (q) : (boOR q).tick = .main (pitchO q)

end

/-!
## Q peak, and registration

Through the assigned lane we take the whole path of the cleared
deformation. Its cumulative peak at a fixed prescription time
is the anchor for issuing the slope mask. We pay for that peak
before registration of any slots.
-/

section

open MovingDomain NonlinearStack Orr
open Material (Farm)

variable [Scale]

/-- Read shapes from a path. -/
def seat (launch : 𝓡) (f : GramTriple) (p : Path) : Seat where
  launch := launch
  frame t := f.push (p t).1
  grad t := A (p t)

/-- Path of a motion along a section. -/
def line (Y : StressInverse.Vec) (x : AsymptoticVector3) : Path :=
  fun t => (MovingDomain.frame Y (t,x), MovingDomain.frame (MovingDomain.dot Y) (t,x))

variable [Params]

/-- Peak cap, covering K banner label shifts (with room to spare vertically). -/
def qCaps : Set AsymptoticVector3 :=
  {v | ‖v‖ ≤ ki (-0.979) ∧ ‖v 2‖ ≤ (price 802)⁻¹}

variable [Material.Farm] [FinalInsertion.InsertionBounds]

open FinalInsertion.InsertionBounds

/-- Q seats, tested on `landQ`. -/
def seatQ (i : Fin 6) (x : AsymptoticVector3) := seat base.launch (frameQ i) (line base.Y x)

abbrev highQ := peakQ base.act seatQ

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Cadence.Act]
variable [Badge] [FinalInsertion.Collars]

/-- Peak regularity at the Q stations. -/
class HighQ : Prop where
  ni (i) : NearlyInternalOn (Function.uncurry (highQ i)) (irange 0 (topQ i) ×ˢ landQ i)
  reg (i) : ∀ b ∈ irange 0 (topQ i), RegularOn (highQ i b) (landQ i)
  jet (i) : ∀ b ∈ irange 0 (topQ i), ∀ x ∈ landQ i,
    JetBound qCaps (fun y => highQ i b y - highQ i b x) x (ki (-0.1))

def pitchQ : Cue → Slot 16
  | .probe => 1
  | _ => 0

variable [FinalInsertion.Room] [FinalInsertion.Harp]

abbrev boQ := FinalInsertion.relay.booth ∘ pitchQ

/-- The assigned tags at each Q site. -/
def HearQ.q : Ear (Fin 19) 6 := (scoreQ highQ).heard angQ

variable [FinalInsertion.Stage] [FinalInsertion.Gates]

/-- Q static registration. -/
class RungQ : Prop where
  q (dark) : (rigQ highQ).Grip (FinalInsertion.flag dark) boQ 0 HearQ.q 1

end
end PressureFeedback.LeadingFrame

end

end OAI.MathematicalPhysics.NavierStokes

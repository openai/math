module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReferenceMotion.Screen
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Repinning.Forecast
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Schedule
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Material.Beacon.Statement
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Moments.MomentAPI
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Timing
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ReachKernelSynthesis
import OAI.Analysis.AsymptoticField.SpacetimeFrames
import OAI.Analysis.AsymptoticField.Length


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.PlanarIsometry
open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ReferenceMotion

open Cadence Ports HarmonicTransfer JoinedLayer BufferedCylinder Material Analysis.AsymptoticField
open LaunchLabels Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

theorem exposure_subset_common [Params] [FarApart] [Day] [Hall] [Dates]
    {i} (hi : i ≤ t1.m) : exposure ⊆ common i := by
  intro t ht
  have h : 0.99 < t := ExposureLaw.later ht
  exact ⟨ht.1, t, (Dates.gate_le hi).trans
    (Dates.park_lt.le.trans
      (le_trans (by norm_num [BufferedCylinder.tEnd]) h.le)), Cadence.collar_self⟩

/-!
## Reading the reference

Interfaces to the cleat accounting; propagator and early exterior
estimates at reference points.
-/

section
variable [p : Params]

/-- Early on, unit-ball containment suffices for safety. -/
class Safety [Return.Baseline] : Prop where
  early {t : 𝓡} : t ≤ 0.37 → ∀ y, ‖y‖ ≤ 1 → Repinning.Safe t y

variable [Day] [Hall] [Plate]

namespace Plate

open Repinning (Safe)

/-- Safety persists even when using the virtual launches. -/
class Clear [Farm] [Return.Baseline] : Prop where
  label {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ work, Safe t (y i (t, x))
  cavity : ∀ t ∈ exposure, ∀ x ∈ work, ‖Slot.rStar‖ ≤ ‖y 0 (t, x) - Slot.center t‖

/-- At safe points, the incident field on a whole screen is given
by the cleat baseline on the suffix; shorter version before it. -/
class Incident [Repinning.Base] [Return.Baseline] : Prop where
  actual : ∀ t ∈ (LaunchDepth.Track.screen t1) 0, ∀ y, Safe t y →
    (play 0).ambient t y = Repinning.Pack.ambient 0 t y
  shorter {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ y, Safe t y →
    (play i).ambient t y = Repinning.Pack.shorter 0 t1 i t y
  suffix {i} : i ≤ t1.m → ∀ t ∈ common i, ∀ y, Safe t y →
    (play i).ambient t y = Repinning.Pack.ambient 0 t y

/-- Through parking (on itinerary zero).
The primary self field is small globally through one derivative; the
first variation (at exterior points) is also estimated with actual jets. -/
class Exterior [Page] : Prop where
  leading : ∀ t ∈ Icc Page.launch Day.park, ∀ x,
    let b := ((play 0).layer.base t).b; let A := Real.exp (-p.B 240) / depth 0 t
    ‖b x‖ ≤ A ∧ ‖jacobianWithin univ b x‖ ≤ A
  first_variation : ∀ t ∈ Icc Page.launch Day.park, ∀ x, 1 < ‖x‖ →
    JetBound (Metric.closedBall 0 HyperfiniteJoining.sight ×ˢ Metric.closedBall 0 ‖x‖)
      (Function.uncurry (play 0).layer.b1) (t, x) (rough / depth 0 t)

/-- Source follows itinerary zero, fading in after launch.
Fully present from the first gate on. -/
class Source [Repinning.Base] [Capacity] [Transfer.Nominal] [Slot.Stress] [Page] : Prop where
  eq : ∀ t ∈ hours, Repinning.Base.source t =
    Transfer.Nominal.fade t • (play 0).layer.combined t
  zero {t} : t ≤ Page.launch ∨ ‖t - Page.launch‖ < Cadence.collar →
    Transfer.Nominal.fade t = 0
  present : ∀ t ∈ common 0, Transfer.Nominal.fade t = 1
  reg : Regular Transfer.Nominal.fade
  width (t) : JetBound (Metric.closedBall 0 small⁻¹) Transfer.Nominal.fade t 1
  range (t) : Transfer.Nominal.fade t ∈ Icc 0 1

end Plate

abbrev lightToll := Real.exp (p.B 298)

/-- Cost for geometric probes on a suffix including the gate. -/
def toll (n : ℕ) := lightToll * (R₁ n) ^ 1000000000

namespace Plate

/-- Cheap regular-gradient propagator from any positive-index gate on.
Both directions. The reference point can shift by a position error.
The slot history is allowed a cheap error (hence one can use an
incumbent, raw or effective). -/
class Reserve [Farm] [Repinning.Base] : Prop where
  stable {i : ℕ} (h : i ≠ 0) (hi : i ≤ t1.m)
    {s t} (sub : uIcc s t ⊆ common i) {q : 𝓡 → AsymptoticVector3} {H : Ports.Line}
    (nq : NearlyInternalOn q (uIcc s t)) (nh : NearlyInternalOn H (uIcc s t))
    (x : AsymptoticVector3) (hx : x ∈ work)
    (close : ∀ r ∈ uIcc s t, ‖q r - y 0 (r, x)‖ ≤ Real.exp (-p.B 303))
    (paid : ∀ r ∈ uIcc s t, ‖H r - Repinning.Base.effective r‖ ≤ Real.exp (-p.B 301) ∨
      ‖H r - Repinning.Base.regular r‖ ≤ Real.exp (-p.B 301)) :
    LinStable (clin (fun r => Slot.regField (H r)) q) s t (toll i)

end Plate

end

/-!
## Velocity laws of the reference

Both through-screen on marker regions and during the stage on a
larger disk. Self fields, launches, impulse gauges for the circle.
-/

section
open MovingDomain

namespace Playhead

/-- Incident on labels, using shorter baseline. -/
def air [Params] [Day] [Hall] [Repinning.Base] (P : Playhead) (i : ℕ) (z : 𝓡 × AsymptoticVector3) :=
  Repinning.Pack.shorter 0 t1 i z.1 (P.y z)

/-- Physical impulse, on labels. Used on stage. -/
def cash (P : Playhead) (z : 𝓡 × AsymptoticVector3) := ((P.F z)⁻¹)ᵀ *ᵥ P.m z

/-- Primary self field, on the whole of space. -/
def leading (P : Playhead) (t : 𝓡) := (P.layer.base t).b

variable [p : Params] [Day] [Hall]

/-- Current laws, through a time region. -/
structure Live [Page] [Farm] [Repinning.Base] (P : Playhead)
    (n : AsymptoticVector3 → AsymptoticVector3)
    (i : ℕ) (U : Set 𝓡) (Ω : Set AsymptoticVector3) : Prop where
  pure : Euler (U ×ˢ Ω) (U ×ˢ yard 1) P.y (P.air i) 0
  circle : Delta (U ×ˢ Ω) (U ×ˢ yard 6) P.y P.credit 0 (-sdivY P.y P.circle)
  regular : RegularOn P.circle (U ×ˢ Ω)
  inside : Inside (U ×ˢ Ω) (U ×ˢ yard 6) P.circle
  self0 : ∀ t ∈ U, freeze (glow (U ×ˢ Ω) P.y (MovingDomain.dot P.y)) t = P.leading t
  self1 : ∀ t ∈ U, freeze (glow (U ×ˢ Ω) P.y P.credit) t = P.layer.b1 t
  start0 : Launch Ω (freeze P.y (t1.start i)) (freeze (MovingDomain.dot P.y) (t1.start i)) n
  start1 : Launch Ω (freeze P.y (t1.start i)) (freeze P.credit (t1.start i))
    (freeze P.m (t1.start i))
  column : ∀ z ∈ U ×ˢ Ω, (P.circle z * ((P.F z)⁻¹)ᵀ) *ᵥ asymptoticUnitVec 2 = 0
  tangent : ∀ z ∈ U ×ˢ Ω, ∀ j k : Fin 3, j ≠ 2 → k ≠ 2 →
    let A := strainY P.y z
    let F := P.F z
    (Fᵀ * (Aᵀ - A) * F) j k = 0

/-- Physical impulse represents the first variation as its Leray projection.
The **pulled-back** compact impulse at launch agrees with `m`,
which is vertical at launch by `FrontLaw`. -/
structure CashLaw [Page] [Farm] [Address] (P : Playhead)
    (i : ℕ) (k : Set AsymptoticVector3) : Prop where
  reg : RegularOn P.cash (stage i ×ˢ Address.disk)
  inside : Inside (stage i ×ˢ Address.disk) (stage i ×ˢ k) P.cash
  launch (x) : x ∈ Address.disk →
    (P.F (t1.start i, x))ᵀ *ᵥ P.cash (t1.start i, x) = P.m (t1.start i, x)
  representation : ∀ t ∈ stage i, NearlyInternal.cLeray
    (put Address.disk (freeze P.y t) (freeze P.cash t)) =
    P.layer.b1 t
  evolution : ∀ z ∈ stage i ×ˢ Address.disk,
    let A := strainY P.y z
    MovingDomain.dot P.cash z + Aᵀ *ᵥ P.cash z =
      (Aᵀ - A) *ᵥ P.credit z - sdivY P.y P.circle z

end Playhead

namespace Plate

variable [Params] [Day] [Hall] [Page] [Farm] [Address] [Repinning.Base] [Plate]

/-- Velocity and impulse laws for this full itinerary family. -/
class CurrentLaws : Prop where
  screen {i r} : i ≤ t1.m → 6 < r → r < 9 →
    (play i).Live n i (LaunchDepth.Track.screen t1 i) (yard r)
  disk {i} : i ≤ t1.m → (play i).Live n i (stage i) Address.disk
  cash {i} : i ≤ t1.m → (play i).CashLaw i k
  support : Function.support (ccurl univ n) ⊆ yard 1
  support1 {i} : i ≤ t1.m → Function.support (ccurl univ
    (freeze (play i).m (t1.start i))) ⊆ yard 6

end Plate

/-!
### Reference motion spin

The simple-form Cauchy invariant through playback.
-/

namespace Plate

variable [Params] [Day] [Hall] [Farm] [Plate]

/-- Signature vorticity in labels: horizontal and tangent to the label circles. -/
def spin (x : AsymptoticVector3) := Farm.garden.b x • O2.spin x

/-- Label impulse and full-screen Cauchy identity. -/
class SpinLaw : Prop where
  impulse : ccurl univ n = spin
  skew {i} : i ≤ t1.m → ∀ z ∈ (LaunchDepth.Track.screen t1) i ×ˢ work,
    let F := (play i).F z
    let d := MovingDomain.dot (play i).F z
    ∀ v, (Fᵀ * d - dᵀ * F) *ᵥ v = spin z.2 ⨯₃ v

/-- Base identity through disk or screen. -/
structure Turn (i : ℕ) (S : Set (𝓡 × AsymptoticVector3)) : Prop where
  move : Move S (y i)
  skew : ∀ z ∈ S, let ω := ((play i).layer.base z.1).ω (y i z)
    ω = (play i).F z *ᵥ spin z.2 ∧ ‖ω‖ =
      ‖(strainY (y i) z)ᵀ - strainY (y i) z‖

/-- Vorticity transport and size in terms of the skew velocity gradient. -/
class Turns [Address] : Prop where
  screen {i} : i ≤ t1.m → Turn i (LaunchDepth.Track.screen t1 i ×ˢ work)
  disk {i} : i ≤ t1.m → Turn i (stage i ×ˢ Address.disk)

end Plate

end

/-!
## Prices of the reference

Our basic estimates work on yard regions of any radius below 9.
The widths are `rate t` in time, `width` in space
(horizontal) and additionally divided by depth cubed vertically.
The `Hero` format in Geo lets the user turn this into ribbon claims
on their actual rates.

Recall the string vector on the band, equal to deformation applied
to the fixed label spin. Allowing the `price` slack, it has size
on the scale of inverse depth (both upper and lower bounds). We have
the same upper bound for the circle stress.

Two extra, complementary bounds:
* **Sharper**, through cut. Here the curl is also tiny on the
  scale of the normalized matrices.
* Coarse first-variation costs, allowing large powers of depth.
  Intended for direct use on suffixes at not-too-great depth.
-/

section
variable [p : Params] [Day] [Hall]

abbrev width := (Real.exp (p.B 295))⁻¹
abbrev price := Real.exp (p.B 296)
abbrev sharp := Real.exp (p.S 208)

abbrev cone (t : 𝓡) (d : ℝ) := Geo.cone d (rate t) width

namespace Playhead

/-- Sharp bounds at a point (normalized frame and skew velocity gradient). -/
structure Trim (P : Playhead) (d : ℝ) (z : 𝓡 × AsymptoticVector3) : Prop where
  frame : ‖Geo.fb P.y d z‖ ≤ sharp
  inverse : ‖(Geo.fb P.y d z)⁻¹‖ ≤ sharp
  skew : ‖Geo.skew P.y z‖ ≤ Real.exp (-p.B 240) / d

/-- Estimate including one actual time derivative. -/
def Duo {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    {E₀ : ℕ → Type} [Model E E₀]
    (d : ℝ) (f : 𝓡 × AsymptoticVector3 → E) (z : 𝓡 × AsymptoticVector3) (B : ℝ) :=
  JetBound (cone z.1 d) f z B ∧ JetBound (cone z.1 d) (MovingDomain.dot f) z B

/-- String quantities. The first three fields in particular
entail that the length lies on the inverse-depth scale. -/
structure Length [Page] [Farm] (P : Playhead) (d : ℝ) (z : 𝓡 × AsymptoticVector3) : Prop where
  length : Duo d P.D z (price / d)
  positive : 0 < P.D z
  reciprocal : Duo d (fun p => (P.D p)⁻¹) z (price * d)
  axis : Duo d P.axis z price
  string : Duo d P.string z (price / d)
  stress : Duo d P.circle z (price / d)

end Playhead

abbrev coarse (d : ℝ) := price * d ^ 2000000

namespace Plate

variable [Plate]

/-- Basic estimates through placement and motion. -/
class Charges [Farm] [Page] : Prop where
  slice {i r} : i ≤ t1.m → r < 9 → ∀ t ∈ (LaunchDepth.Track.screen t1) i,
    Geo.Hero (y i) (yard r) t (d₁ i t) price (rate t) width ∧
    Geo.HeroFine (y i) (yard r) t (d₁ i t) price
  length {i r} : i ≤ t1.m → r < 9 → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ yard r,
    (play i).Length (d₁ i t) (t, x)
  credit {i r} : i ≤ t1.m → r < 9 → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x ∈ yard r,
    Playhead.Duo (d₁ i t) (play i).credit (t, x) (coarse (d₁ i t))

/-- Low cost frame through cut, tiny skew relative to inverse depth.
We also have these gains on the larger disk through the stage. -/
class Sharp [Farm] [Address] [Appointment] : Prop where
  through {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, t ≤ cut → ∀ x ∈ work,
    (play i).Trim (d₁ i t) (t, x)
  disk {i} : i ≤ t1.m → ∀ t ∈ stage i, ∀ x ∈ Address.disk,
    (play i).Trim (d₁ i t) (t, x)

end Plate

/-- Gesture **before** multiplying by the excursion fraction. -/
def gesture [Signal] := -Signal.dip

namespace Plate

variable [Plate] [Signal]

/-- Work increment along the motion, from launch. -/
def workUp (i : ℕ) (z : 𝓡 × AsymptoticVector3) :=
  intervalIntegral (t1.start i) z.1
    (fun s => -(dirDerivWithin univ 1 gesture s * (play i).D (s, z.2)))

/-- Fractional taper and accumulation of work on weighted labels. -/
class Work [Farm] [Page] [Program.Percent] [Appointment] : Prop where
  gamma (t) : Page.gamma t = 1 + Program.Percent.frac * gesture t
  reg : Regular gesture
  width (t) : JetBound (Metric.closedBall 0 small⁻¹) gesture t 1
  zero : ∀ t ∈ front, gesture t = 0
  paid {i} : i ≤ t1.m → ∀ t ∈ (LaunchDepth.Track.screen t1) i, ∀ x, Farm.garden.a x ≠ 0 →
    0 ≤ workUp i (t, x) ∧ (paid ≤ t → price⁻¹ ≤ ‖workUp i (t, x)‖)

end Plate

end

/-!
## Static geometry of the reference

Cf. Paper II, A19 (including Observation patches).
The material atlases on suffixes, with cylinder hits through
exposure, and persistence of yard images with a sharp margin.

To provide an `Atlas` at base `B` we don't need the width
condition `w ≤ (bill B)⁻¹` of `Prices`; just `w ≤ rate`.

Through exposure (depth one), can charge beacon at the base
`lightToll`, with genuine spatial derivatives too.
-/

section
open Moments

variable [p : Params]

abbrev gap (d : ℝ) := Real.exp (-p.B 282) / d

namespace Plate

variable [Day] [Hall] [Plate] [Farm]

/-- Region swept out by yard points at this time. -/
def seen (i : ℕ) (t : 𝓡) (r : ℝ) := (fun x => y i (t, x)) '' yard r

/-- The moved region has a gap and is hit exactly even by nearby regular maps. -/
class Room : Prop where
  buffer {i t r} : i ≤ t1.m → t ∈ (LaunchDepth.Track.screen t1) i → r < 9 →
    ∀ z ∈ seen i t r, Metric.closedBall z (gap (depth i t)) ⊆ seen i t r
  keep {i t r} : i ≤ t1.m → t ∈ (LaunchDepth.Track.screen t1) i → r < 9 →
    ∀ (f : AsymptoticVector3 → AsymptoticVector3), RegularOn f (yard r) →
    (∀ x ∈ yard r, (jacobianWithin univ f x).det ≠ 0) →
    (∀ x ∈ yard r, ‖f x - y i (t, x)‖ ≤ gap (depth i t)) →
    f '' yard r = seen i t r

/-- Orbit of a fixed parcel. -/
def parcel (x : AsymptoticVector3) (t : 𝓡) := y 0 (t, x)

/-- Atlas paid through all suffixes. The very same atlas works for
full-time support control (on a suffix) and cavity sampling. -/
structure Guide (r s : ℝ) (Γ : Profile) : Prop where
  covers : ∀ t ∈ (LaunchDepth.Track.screen t1) 0, seen 0 t r ⊆ (fun a => Γ (t, a)) '' Moments.box
  inside {i B} : i ≤ t1.m → toll i ≤ B →
    ∀ t ∈ common i, tube B⁻¹ Γ t ⊆ seen 0 t s
  atlas {i B I w} : i ≤ t1.m → toll i ≤ B → I ⊆ common i →
    (∀ t ∈ I, w t ≤ rate t) → ∀ d, Atlas B I w d Γ
  stage {B I w} : (toll t1.m ≤ B) → I ⊆ exposure →
    (∀ t ∈ I, w t ≤ rate t) → Prices B I w → ∀ d, Stage B I w d Γ

/-- Parcel costs, material atlases and cylinder coverage. -/
class Static : Prop where
  exposed {i} : i ≤ t1.m → exposure ⊆ common i
  on_air : exposure ⊆ (LaunchDepth.Track.screen t1) 0
  clear : ∀ t ∈ exposure, ∀ x ∈ work, 1 ≤ ‖position t (parcel x t)‖
  puncture : (yard 1).Nonempty
  regular : ∀ x ∈ work, RegularOn (parcel x) (LaunchDepth.Track.screen t1 0)
  parcel {r} : r < 9 → ∀ x ∈ yard r, ∀ t ∈ (LaunchDepth.Track.screen t1) 0, ∀ w ≤ rate t,
    ∀ A ≥ price, ∀ d, Paid d (steps w) 1 (parcel x) t A
  guide {r s} : 1 ≤ r → r < s → s < 9 → ∃ Γ, Guide r s Γ
  margin {i B} : i ≤ t1.m → toll i ≤ B → ∀ t ∈ common i, B⁻¹ ≤ gap (depth 0 t)
  order {i} : i ≤ t1.m → price ≤ toll t1.m ∧ toll t1.m ≤ toll i

open Beacon

/-- Reference length in a lane direction (not assumed horizontal). -/
def ruler (v : AsymptoticVector3) (x : AsymptoticVector3) := clen (Beacon.frame 1 x *ᵥ v)

/-- Quiet observation patches: samples on the cylinder are accessible,
axes calibrate there, lengths stable relatively. Quantitative through
exposure. -/
class Signals : Prop where
  hit {r χ} : Station r χ → ∀ t ∈ exposure, ∀ θ h, ∃ x,
    χ x = 1 ∧ ‖position t (y 0 (t, x)) - sample θ h‖ ≤ precision ∧
    ‖(play 0).axis (t, x) ⬝ᵥ sample θ 0‖ ≤ precision ∧
    ‖(play 0).axis (t, x) 2‖ ≤ precision
  slow {r} : r < 9 →
    Slow exposure rate (steps width) (yard r) lightToll (y 0) ∧
    Slow exposure rate (steps width) (yard r) lightToll (play 0).axis
  unit : ∀ t ∈ (LaunchDepth.Track.screen t1) 0, ∀ x ∈ work, let e := (play 0).axis (t, x); e ⬝ᵥ e = 1
  ratio {r χ i} : Station r χ → i ≤ t1.m → ∀ t ∈ exposure, ∀ x, χ x ≠ 0 →
    ‖(play i).D (t, x) / Slot.rStar - 1‖ ≤ precision ∧
    ∀ v ≠ 0, ‖clen ((play i).F (t, x) *ᵥ v) / ruler v x - 1‖ ≤ precision
  reg {v : AsymptoticVector3} : v ≠ 0 → RegularOn (ruler v) work
  priced {v : AsymptoticVector3} {r} : ‖v‖ = 1 → r < 9 → ∀ x ∈ yard r, 0 < ruler v x ∧
    JetBound (steps lightToll⁻¹) (ruler v) x lightToll ∧
    JetBound (steps lightToll⁻¹) (fun x => (ruler v x)⁻¹) x lightToll

end Plate

end

/-! ## Marker bands, vorticity and working region -/

section

lemma pull_unique {A : AsymptoticMatrix3} (h : A.det = 1) : Function.Injective A.mulVec :=
  Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det A).mpr (by rw [h]; exact isUnit_one))

variable [Farm]

open Farm

variable [Params]

lemma work_region [YardLaws] : OpenRep work :=
  YardLaws.bands.open_band _

lemma spin_yard [YardLaws] {x} (hx : x ∉ yard 1) : Plate.spin x = 0 := by
  have : garden.b x = 0 := of_not_not fun h => hx (band_one (YardLaws.bands.profile_support h))
  rw [Plate.spin, this, zero_smul]

end

/-! ## Transported tangents -/

variable {z : 𝓡 × AsymptoticVector3}

lemma Playhead.rescale {P : Playhead} : P.D z • P.axis z = P.string z := by
  by_cases h : P.string z = 0
  · simp [Playhead.axis, h]
  rw [Playhead.axis, Playhead.D, smul_smul, mul_inv_cancel₀ (clen_eq_zero.not.mpr h), one_smul]

variable [Params] [Page] [Farm]

namespace Playhead.Steps

variable {P : Playhead} {U : Set 𝓡} {Ω : Set AsymptoticVector3} (a : P.Steps U Ω)
include a

lemma string_eq {t} (ht : t ∈ U) {x} (hx : x ∈ work) :
    P.string (t, x) = (P.layer.base t).W (P.y (t, x)) := by
  rw [Playhead.string, Playhead.F, jacobianWithin_mulVec]
  exact ((a.snap t ht).tangent _ hx).symm

lemma string_ne (hz : z ∈ U ×ˢ work) : P.string z ≠ 0 :=
  (a.string_eq hz.1 hz.2).trans_ne ((a.snap _ hz.1).live _ hz.2)

lemma band_reg {S}
    (o : IsOpen S) (h : S ⊆ U ×ˢ Ω) (j : S ⊆ U ×ˢ work) :
    RegularOn P.D S ∧ RegularOn P.axis S := by
  have s : RegularOn P.string S :=
    ((a.reg.mono h).frame o).mulVec (RegularOn.id.snd.clm O2.spin)
  have d : RegularOn P.D S := s.clen fun _ hz => a.string_ne (j hz)
  exact ⟨d, (d.inv (fun _ hz => clen_eq_zero.not.mpr (a.string_ne (j hz)))).smul s⟩

end Playhead.Steps

namespace Plate

variable [Day] [Hall] [Plate] [LaunchLabels.Address] [OnScreen] {i : ℕ} (hi : i ≤ t1.m)
include hi

lemma string_ne (hz : z ∈ (LaunchDepth.Track.screen t1) i ×ˢ work) : (play i).string z ≠ 0 :=
  (OnScreen.steps hi).string_ne hz

lemma length_pos (hz : z ∈ (LaunchDepth.Track.screen t1) i ×ˢ work) : 0 < (play i).D z :=
  clen_pos.mpr (string_ne hi hz)

lemma band_reg [YardLaws] :
    RegularOn (play i).D (LaunchDepth.Track.screen t1 i ×ˢ work) ∧
      RegularOn (play i).axis (LaunchDepth.Track.screen t1 i ×ˢ work) :=
  (OnScreen.steps hi).band_reg
    ((LaunchDepth.Track.open_screen t1 i).prod work_region).isOpen .rfl .rfl

end Plate
end PressureFeedback.ReferenceMotion

end

end OAI.MathematicalPhysics.NavierStokes

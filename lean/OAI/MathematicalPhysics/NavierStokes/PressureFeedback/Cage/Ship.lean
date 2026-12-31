module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.DiagnosticRightInverse
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Guard.ExteriorEstimatesForOneMatchedSlot
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Cage.Castle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.RankOneShear.StripEstimate
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Grid
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Yard
public import OAI.Analysis.AsymptoticField.MovingDomain.LinearizedEuler
public import OAI.Analysis.ODE.CompleteFlow.Definition
public import OAI.Analysis.AsymptoticField.VecDescent

/-!
# Through the cage: principal estimates (III §RW)

Interface with external consumers:

* times and intervals, late patch sites;
* clearance and resulting ambient velocity requirements;
* nominal velocity, shear and Euler transport in the protected
  core; comparison with the field of II on the exterior;
* stability and smooth flow at the field of scales, and
  flow representatives and tail masks at the raw level.

Inputs to the internal Cage argument here include
`Atmosphere` and `Forecast`, and shear geometry `Sites.Lurch`
(when testing `Rigidity`). The results include clearance `Cabinet`
(for getting the ambient estimates), and downstream estimates
for `u` and for flow and transport, also for use in the weave.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.Trajectory OAI.Analysis.ODE.CompleteFlow
open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.Restart
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Cage

open Analysis.AsymptoticField Set HarmonicTransfer Guard ChamberPackets
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-!
## Material sites

Motions on the long patch, starting at gate B.
These suffice for the shear transfer; they need not include the last
relabeling.
-/

section
open BufferedCylinder Cadence

/-- Positions in Eulerian slot variables on the long patch. -/
class Sites [Scale] where
  Y : 𝓡 × AsymptoticVector3 → AsymptoticVector3

variable [Scale] [Params] [Day] [Hall]

abbrev onset := t1.gate nodeB

abbrev late := Set.Icc onset Slot.last

end

/-!
## Nominal cage times

Two decompositions:
* whole $dSpan$: early, then ReelClock.span
* through ReelClock.span: deep, then late

Our late interval, starting at the B gate, straddles parking.
`legacy` is when the II vorticity plays.
-/

section
open BufferedCylinder Day ReelClock

variable [Scale] [Params] [Day] [Hall]

abbrev legacy := Icc launch Slot.last

class Hours : Prop where
  start : dStart < launch
  startB : launch < onset
  parking : onset < park
  before : park < 1

section
variable [Hours]

namespace Hours

lemma launch_park : launch < park := startB.trans parking

lemma park_last : park < Slot.last := before.trans Slot.one_lt_last

lemma onset_last : onset < Slot.last := parking.trans park_last

lemma late_legacy : late ⊆ legacy := Icc_subset_Icc_left startB.le

lemma legacy_d : legacy ⊆ dSpan := Icc_subset_Icc_left start.le

end Hours
end

variable [ReelClock]

abbrev early := Icc dStart ent

abbrev deep := Icc ent onset

class Slots : Prop where
  start : dStart < ent
  entering : ent < launch
  finish : fin = Slot.last

namespace Slots
variable [Slots] [Hours]

lemma ent_onset : ent < onset := entering.trans Hours.startB

lemma onset_fin : onset < fin := finish.symm ▸ Hours.onset_last

lemma early_d : early ⊆ dSpan :=
  Icc_subset_Icc_right (ent_onset.trans Hours.onset_last).le

lemma deep_span : deep ⊆ ReelClock.span := Icc_subset_Icc_right onset_fin.le

omit [Hall] [Hours] in
lemma legacy_span : legacy ⊆ ReelClock.span :=
  Icc_subset_Icc entering.le finish.ge

lemma late_span : late ⊆ ReelClock.span := Hours.late_legacy.trans legacy_span

omit [Hall] [Hours] in
lemma span_d : ReelClock.span ⊆ dSpan := Icc_subset_Icc start.le finish.le

omit [Hours] in
lemma cases {t} (ht : t ∈ ReelClock.span) : t ∈ deep ∨ t ∈ late := by
  rcases le_total t onset with l | l
  · exact .inl ⟨ht.1, l⟩
  · exact .inr ⟨l, ht.2.trans finish.le⟩

end Slots

end

/-!
## Atmosphere requirements for the main chamber

The Col ambient velocity is the ambience used for the nominal
movement. Clearance data is used in building this velocity.
-/

section
open IV ReturnCalibration

variable [Scale]

/-- Velocity through the secure core; includes pin correction. -/
abbrev weather [Params] [Repinning.Base] [Coupon] := Coupon.ideal.ambient

section
variable [p : Params] [Rooms]

/-- Clearance. The region of interest lies in the narrow radius through
the blending phase. Later it avoids the moving singularity. -/
class Cabinet : Prop where
  wide {t x} : t ∈ dSpan → 0 < Rooms.d t x → ‖x‖ ≤ ‖Rc‖
  narrow {t x} : t ∈ dSpan → 0 < Rooms.d t x →
    t ≤ 0.30 + 0.2 * (cpowN (p.S 210))⁻¹ → ‖x‖ ≤ ‖cpowN (Ex.Rc / 2)‖
  clear {t x} : t ∈ dSpan → 0 < Rooms.d t x → 1 ≤ t →
    ‖Rc‖ / Real.exp (p.S 1170) < ‖Nscl • (x - Slot.center t)‖

end

section
wvariable Shoal

lemma continuous_seal {t} (ht : t ∈ dSpan) : Continuous (Rooms.d t) :=
  continuousOn_univ.mp (Shoal.main.ni.comp ((NearlyInternalOn.const t).prod .id)
    (fun _ _ => ⟨ht, trivial⟩)).continuousOn

end

variable [Params] [Cloud] [Rooms]

/-- Col prices; also connection to the raw velocity seen by masks (even
if we use an independent smooth representative when building masks). -/
class Atmosphere : Prop where
  smooth : RankOneShear.Smooth dSpan Cloud.H
  sol {t} : t ∈ dSpan → cdiv univ (Cloud.H t) = 0
  jet {t} : t ∈ dSpan → ∀ x,
    JetBound (Metric.closedBall 0 (micro 200)) (Cloud.H t) x (large 299.6)
  rep {T t X x} : Represents T t → (Ev i, T i ∈ PhysicalCascade.wakes i) →
    VRep X x → 0 < Rooms.d t x →
      VRep (fun i => Cloud.sky i (T i) (X i)) (Cloud.H t x)

open Coupon in
/-- The ambience looks like the lifted ports. Within unit radius
it agrees exactly with the effective-field version that drives
the K geometry. Both claims within the cage. -/
class Forecast [Repinning.Base] [Coupon] : Prop where
  gap {t x} : t ∈ dSpan → 0 < Rooms.d t x →
    VGap Cloud.H (Ports.incident ideal.H ideal.J) (micro 299.8) t x
  core {t x} : t ∈ dSpan → 0 < Rooms.d t x → ‖x‖ ≤ 1 →
    Cloud.H t x = weather t x

end

/-!
## Sitewise nilpotent geometry on the late interval

Shear on an arbitrary set of times visited by RY.
-/

namespace Sites
open BufferedCylinder Material MovingDomain

variable [Scale] [Params] [Day] [Hall] [Farm] [Sites]

/-- Sitewise single shear through an arbitrary set of late times. -/
def Lurch (I : Set 𝓡) (C : 𝓡) : Prop :=
  ∀ x ∈ yard 8, ∃ M, RankOneShear.Shear M ∧
    ∀ t ∈ I ∩ late, ‖C • strainY Y (t, x) - M‖ ≤ Guard.micro 630

end Sites

/-!
## Earth-frame velocity and shear transfer

The shear assumption in the strip estimate tests actual Col trajectories.
Here we pass from a statement about sites (on a set of times) to the
corresponding statement about arbitrary trajectories (on intervals
contained in this set).
-/

section
open BufferedCylinder Material

variable [Scale] [Params] [ReelClock] [Cloud] [Basin]

/-- Ambient plus self of the deployed vorticity; used from handoff time. -/
def u : 𝓡 → AsymptoticVector3 → AsymptoticVector3 := Cloud.H + Basin.wind

/-- Transfer of shear from sites to trajectories (including across onset). -/
class Rigidity [Day] [Hall] [Farm] [Sites] : Prop where
  nil {I C} : I ⊆ ReelClock.span → ‖C‖ ≤ Guard.micro 690 → Sites.Lurch I C →
    RankOneShear.NilGeometry I C u (Guard.micro 630)

end

/-!
## Nominal Euler equation on the post interval

Before the shear claim we can issue the velocity itself.
Use `Display` and `Atmosphere` for smoothness through open intervals.
`Winds` is a companion price for its self-velocity.
-/

section
open RankOneShear

variable [Scale] [Params] [ReelClock] [Cloud] [Basin]

/-- The deployed vorticity: exact Euler transport for `u`, support and width. -/
class Sail : Prop where
  sol : Sol ReelClock.span Basin.ω
  eqn {t} : t ∈ ReelClock.span → dt Basin.ω t =
    ccurl univ (fun x => u t x ⨯₃ Basin.ω t x)
  home : Home ReelClock.span 1 Basin.ω
  jet {t} : t ∈ ReelClock.span → ∀ x,
    JetBound (Metric.closedBall 0 (micro 877.3)) (Basin.ω t) x (large 877.3)

end

/-!
## Exterior comparison

Unperiodized nominal self velocity versus the slot field from II.
Claim is in Col coordinates; see the wall weave for raw representatives.
-/

section
open Transfer

variable [Scale] [Params] [ReelClock] [Rooms] [Basin]

/-- Self velocity estimates, including spatial jets in the exterior. -/
class Winds : Prop where
  reg {t} : t ∈ ReelClock.span → Regular (Basin.wind t)
  bound {t} : t ∈ ReelClock.span → ∀ x, ‖Basin.wind t x‖ ≤ large 299.9
  jet {t x} : t ∈ ReelClock.span → Rooms.d t x ≤ 0.15 →
    JetBound (Metric.closedBall 0 (micro 300)) (Basin.wind t) x (large 299.9)

/-- Self velocity in the exterior versus the II model. -/
class Outlook [Capacity] [Nominal] [Event] [Slot.Stress] : Prop where
  gap {t x} : t ∈ ReelClock.span → Rooms.d t x ≤ 0.999 →
    VGap Basin.wind Transfer.source (micro 294) t x
  early {t} : t ∈ Icc 0 ReelClock.ent → Transfer.source t = 0

end

/-!
## Protection for the chamber

Through Early only have stability about a collar in general;
later have stability also for high points.
-/

section
variable [Scale]

abbrev beacon (x : 𝓡) := max 0.002 (min 0.998 x)

lemma near_lower {x y : 𝓡} (near : ‖y - x‖ < 1) : x - 0.000004 < y := by
  rw [sub_lt_comm]
  apply col_lt (by norm_num)
  rwa [norm_sub_rev, show (0.000004 : 𝓡) = 250000⁻¹ by norm_num,
    norm_inv, norm_ofNat_col, inv_one]

lemma beacon_lower {x y c : 𝓡} (near : ‖beacon y - beacon x‖ < 1)
    (start : c ≤ x) (lo : 0.004 ≤ c) (hi : c ≤ 0.998) : c - 0.000004 < y := by
  have l : c ≤ beacon x := le_max_of_le_right (le_min hi start)
  rcases lt_max_iff.mp ((sub_le_sub_right l _).trans_lt (near_lower near)) with h | h
  · linarith only [lo, h]
  exact h.trans_le (min_le_right ..)

lemma beacon_close {x y : 𝓡} (start : x ∈ Ioo 0.004 0.996)
    (near : ‖beacon y - beacon x‖ < 1) : |y - x| < 0.000004 := by
  have l := beacon_lower near le_rfl start.1.le (start.2.le.trans (by norm_num))
  refine abs_lt.mpr ⟨by linarith only [l], sub_lt_iff_lt_add.mpr (lt_of_not_ge fun n => ?_)⟩
  rw [norm_sub_rev] at near
  have := beacon_lower near n (by linarith only [start.1]) (by linarith only [start.2])
  linarith only [this]

variable [Params] [Rooms]

abbrev level (t) (x) := beacon (Rooms.d t x)

abbrev collar (t) := {x | Rooms.d t x ∈ Ioo 0.004 0.996}
abbrev high (t) := {x | 0.004 < Rooms.d t x}

/-- Level approximately preserved; tame variation in the collar. -/
structure Protected (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (I : Set 𝓡) : Prop where
  holds {a b y} : uIcc a b ⊆ I → CTraj v y (uIcc a b) →
    ‖level b (y b) - level a (y a)‖ < 1
  collar {a b y} : uIcc a b ⊆ I → CTraj v y (uIcc a b) →
    y a ∈ collar a → LinStable (clin v y) a b tame

variable [Cloud] [Basin] [ReelClock]

class Protection : Prop where
  early : Protected Cloud.H early
  late : Protected u ReelClock.span
  high {a b y} : uIcc a b ⊆ ReelClock.span → CTraj u y (uIcc a b) →
    y a ∈ high a → LinStable (clin u y) a b (large 877)

end

/-!
## Sector of good flow

For a fixed start date, have the smooth flow (and moderate raw
flow representatives, by Smooth lift theory) from a definite
set of positions. Only a spatial width.
-/

section
variable [Scale] [Params] [Rooms]

abbrev coreWidth := micro 877.7

def follow (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3) (a b : 𝓡) :=
  v b ∘ cflow v a b

/-- Estimates for trajectories starting in an open sector `S`. -/
structure GoodSector (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (a b : 𝓡) (S : Set AsymptoticVector3) (M : ℝ) : Prop where
  openS : IsOpen S
  holds {x} : x ∈ S → ‖level b (cflow v a b x) - level a x‖ < 1
  good {x} : x ∈ S → GoodFlow v a b x
  stable {x} : x ∈ S → StableFlow v a b x
  det {x} : x ∈ S → (jacobianWithin univ (cflow v a b) x).det = 1
  jac {x} : x ∈ S → ‖jacobianWithin univ (cflow v a b) x‖ ≤ M
  jet {x} : x ∈ S →
    JetBound (Metric.closedBall 0 coreWidth) (cflow v a b) x (large 877.7) ∧
    JetBound (Metric.closedBall 0 coreWidth) (follow v a b) x (large 877.7)

variable [Cloud] [Basin] [ReelClock]

/-- Protected flow, Col level. -/
class East : Prop where
  early {a b} : a ∈ early → b ∈ early → GoodSector Cloud.H a b (collar a) tame
  post {a b} : a ∈ ReelClock.span → b ∈ ReelClock.span →
    GoodSector u a b (collar a) tame ∧ GoodSector u a b (high a) (large 877)

end

/-!
## A raw flow throughout the protected sector

At each fixed time pair, we record the smooth representative
property in the spatial variables.
-/

section
open scoped ContDiff

/-- Raw representatives of `Cloud.H` early and `u` later.
Even if flow isn't unique in Col, these can define flow representatives
on the protected sectors; see `Tickets`. -/
class Ship where
  early : RepresentativeSequence (ℝ → R3 → R3)
  post : RepresentativeSequence (ℝ → R3 → R3)

variable [Scale]

structure Captain (V : RepresentativeSequence (ℝ → R3 → R3))
    (v : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (I : Set 𝓡) (s : 𝓡 → Set AsymptoticVector3) : Prop where
  smooth : Ev i, ContDiff ℝ ∞ (Function.uncurry (V i)) ∧
    HasCompactSupport (Function.uncurry (V i)) ∧ CompleteVelocity ∞ (V i) univ
  field {T t} : t ∈ I → Represents T t → SMVOn (fun i => V i (T i)) (v t) univ
  track {A B a b} : a ∈ I → b ∈ I → Represents A a → Represents B b →
    SMVOn (fun i => flow (V i) (A i) (B i)) (cflow v a b) (s a)

variable [Params] [Rooms] [Cloud] [Basin] [ReelClock] [Ship]

class Tickets : Prop where
  early : Captain Ship.early Cloud.H early collar
  post : Captain Ship.post u ReelClock.span high

end

/-! ## The seal at handoff time -/

section
open IV PhysicalCascade

variable [Scale] [Params] [ReelClock] [Almanac]

class Handoff : Prop where
  shape : Ev i, 0.13 ≤ ReelClock.a i ∧
    D i (ReelClock.a i) = halo (dRad i)
  finish : ReelClock.b = lastTime

end

/-!
## Smooth witnesses for the tail barrier

Passive masks in nominal coordinates (not periodized).
Used in estimates to propagate the tiny vorticity tails
through a shoulder of seal levels. Constructed by flow
on each side, using a fixed mask at the handoff time.
-/

section
open IV PhysicalCascade
open scoped ContDiff FastVector

class Mantle where
  early : RepresentativeSequence (ℝ → R3 → ℝ)
  post : RepresentativeSequence (ℝ → R3 → ℝ)

variable [Scale] [Params] [Almanac]

/-- Smooth passive mantle through the interval `I`.
The seal comparison goes both ways, even with small slack.
-/
structure Shield (i : ℕ) (I : Set ℝ)
    (v : ℝ → R3 → R3) (r : ℝ → R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Function.uncurry r)
  range {t} : t ∈ I → ∀ x, r t x ∈ Icc 0 1
  low {t x} : t ∈ I → D i t x ≤ 0.01 → r t x = 0
  high {t x} : t ∈ I → 0.99 ≤ D i t x → r t x = 1
  le {t x u} : t ∈ I → u ∈ Icc (0.1 : ℝ) 0.9 → D i t x ≤ u → r t x ≤ u + 0.00001
  ge {t x u} : t ∈ I → u ∈ Icc (0.1 : ℝ) 0.9 → u ≤ D i t x → u - 0.00001 ≤ r t x
  slope {t} : t ∈ I → ∀ x, ‖fderiv ℝ (r t) x‖ ≤ big 286 i
  laplace {t} : t ∈ I → ∀ x, |coordLaplacian (r t) x| ≤ big 879 i
  passive {t} : t ∈ I → ∀ x,
    |deriv (fun s => r s x) t + fderiv ℝ (r t) x (v t x)| ≤ (big 995 i)⁻¹

variable [Cloud] [Castle] [Mantle] [ReelClock]

structure Tail (i : ℕ) : Prop where
  early : Shield i (Icc 0.13 (ReelClock.a i)) (Cloud.sky i) (Mantle.early i)
  post : Shield i (play i) (Cloud.sky i + Castle.wind i) (Mantle.post i)
  seam : Mantle.early i (ReelClock.a i) = Mantle.post i (ReelClock.a i)

/-- Masks with a clean seam between the two phases (`Mantle`). -/
class Shielded : Prop where
  good : Ev i, Tail i

end

end PressureFeedback.Cage

end

end OAI.MathematicalPhysics.NavierStokes

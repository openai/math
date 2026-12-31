module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Statement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Trill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Anchor.Shadow
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Geometry
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.BeaconRegistration.Soft
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Altimeter
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Signal
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.FrameRegistration.Stage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Blend
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ReturnCalibration.Light

/-!
# The sounding dossier

For the final aperture recovery calculation in Paper IV, package our
local data in a *dossier*. Think of an infinitesimal variation through
the solved plays. Here we fix the nominal motion; variation data
include the incident and emitted fields at Main, plus raw-frame pose.
Instead of using access to all the labels, we require only the reports
and a few coarse prices and receipts (`Dossier.Sound`).

* `Periscope`: synthesize and observe an aperture motion using this
  data; in case of a null observation (`MaterialKernel.NullSignal`), recover key pieces.
* `Compass`: comparison gauge (in slot coordinates).
* `Transcript`: regular and exterior velocity jets to be recovered
  at the aperture. Definitions for playing and hearing,
  incorporating actual variation data and *model* fields.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.ValuationHistory OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade
open ReturnCalibration (screen)
open Analysis.AsymptoticField StableCascade FrameRegistration SensingAperture TwoRegionControl VJet
open Set
open scoped FastNormed FastVector FastRealJet FastCol FastMatrix FastVJet
open scoped Matrix Matrix.Norms.Elementwise Topology

variable [Scale] [p : Params]

/-!
## Recovery target

Paper IV GR. Weak control of the signal for the viscosity test.
`Muffled`: velocity output is weakly small on a side shell.
`Recovered`: additionally, control of the registered incident jet.
-/

abbrev BeaconRegistration.row := Ioo (0.137 : Tm) 0.143
abbrev BeaconRegistration.fine (i : Bool) (q : ℝ) := Real.exp (-q * gain i)

namespace ShellMeasurement
open BeaconRegistration

variable [FarApart]

/-- At the side radius, velocity output on the reading interval admits
an approximately matching extension, weak-small in the strong window. -/
def Muffled (s : Stops) (f : CapsuleExposure.Fax.X) : Prop :=
  ∀ x : AsymptoticVector3, ‖x‖ = ‖rSide‖ → ∃ h : MCad AsymptoticVector3,
    Soft (win s false) h (SensingAperture.V (-1.09)) ∧
    ∀ t ∈ row, ‖h t - screen f t x‖ ≤ SensingAperture.V (-1.09)

variable [Tests.Cuts] [Registry]

/-- The observation evidence needed before combining viscosity
and ordinary tests for GX. Arguments: infinitesimal incident jet and
infinitesimal main velocity report, in their respective native units. -/
def Recovered (k : Fields) (f : CapsuleExposure.Fax.X) : Prop :=
  ∃ s : Stops, Tests.ti.col - Tests.margin.col ≤ s.strong ∧ Muffled s f ∧
    (∀ i, Soft (win s i) (resizeH (Registry.y k)) (fine i 0.94)) ∧
    ‖resizeH (Registry.y k)‖ ≤ stepFee 899.9

end ShellMeasurement

namespace BeaconRegistration

section

/-!
## Calibration receipts

Paper IV §CF, GJ. Input for observing inside the CW window. Connecting
the booked velocity program to the actual incident field at the solved
reference (absolute estimates here; no rate for the player map).
-/

/-- Resize to aperture (side) scale. -/
abbrev onDeck : FieldsAt →L[𝓡] FieldsAt := cscale (rSide / Rc)

/-- Auxiliary price for the ideal pulses. -/
abbrev seed := stepFee 899

variable [Capacity]

/-- Fixed CW program. -/
class Scheme where
  draft : Script

variable [Scheme]
open Scheme

/-- CW program: nominal velocity jet in Wide units. -/
def broad (t : 𝓡) : FieldsAt := ccut (p.K 1070) (draft.wave t)
def broad' := dirDerivWithin univ (1 : 𝓡) broad

variable [NominalLaunch.Main] [BufferedCylinder.Signal]

/-- Ideal Main pulse, in Narrow units. -/
def thin (t) := nick (NominalLaunch.ideal t)
def thin' := dirDerivWithin univ (1 : 𝓡) thin

variable [FarApart]

/-- Performance and size receipts for the CW program. -/
class Sized : Prop where
  le : Capacity.degree ≤ p.K 1070
  sound : draft.Sound
  offers : Offers draft.base.dwell draft.base.pilot

open Score

/-- Incident field agrees on both scales; time derivatives too
at the Main radius on tested intervals. -/
class Tethered [Score] : Prop where
  wide : ∀ t ∈ Hyper.colRange times, ‖onDeck (H t - broad t.col)‖ ≤ fleck
  fine' : ∀ s i, ∀ t ∈ Hyper.colRange (win s i).span,
    ‖resize (H' t) - thin' t.col‖ ≤ fleck
  skim : ∀ t ∈ Anchor.dawn, ‖resize (broad t) - thin t‖ ≤ fleck
  skim' : ∀ s i, ∀ t ∈ (win s i).span, ‖resize (broad' t) - thin' t‖ ≤ fleck

def gust (t : 𝓡) : AsymptoticVector3 → AsymptoticVector3 :=
  if t < tTurn then 0 else draft.breeze t

/-- Main emission displays the predicted breeze over the aperture. -/
def Luff (F : Hyper ℝ → AsymptoticVector3 → AsymptoticVector3) : Prop :=
  ∀ t ∈ Hyper.colRange times, ∀ x ∈ room,
    ‖rSide⁻¹ • F t (ofSide x) - gust t.col x‖ ≤ SensingAperture.V (-0.95)

end

/-! ## Data for aperture recovery -/

section

/-- Shell from which we price tails. -/
abbrev soundingRing := ns (Ex.ap - 3 * Ex.side)

abbrev sideDisk := {x : AsymptoticVector3 | ‖x‖ ≤ ‖rSide‖}

abbrev harbour := Hyper.colRange (Icc tLoad tBack)

/-- The chamber field has suitable spatial control on a working shell. -/
structure ClearShell (f : CapsuleExposure.Fax.X) : Prop where
  blend : AmbientField.Blend f
  source : ∀ t ∈ harbour, ∃ V, Outgoing V soundingRing ∧ EqOn (screen f t) V sideDisk
  shell : ∀ t ∈ harbour, ∀ x : AsymptoticVector3, ‖x‖ = ‖soundingRing‖ → ‖screen f t x‖ ≤ seed

variable [FarApart]

/-- Local data for a sounding. -/
structure Dossier where
  s : Stops
  /-- Nominal Main report. -/
  f : CapsuleExposure.Fax.X
  /-- Main variation, intrinsic coordinates. -/
  w : CapsuleExposure.Fax.X
  /-- Incident variation. -/
  k : FrameRegistration.Fields
  /-- Variation of Main placement in raw coordinates. -/
  pose : MCad CFrame3

/-- Matrix for dilation + rotation. -/
def swivel (z : CFrame3) : AsymptoticMatrix3 := z.1 • 1 + crossHat z.2.1

/-- Spatial frame variation at fixed raw point. -/
def swing (z : CFrame3) (F : AsymptoticVector3 → AsymptoticVector3)
    (x : AsymptoticVector3) : AsymptoticVector3 :=
  swivel z *ᵥ F x - jacobianWithin univ F x *ᵥ (swivel z *ᵥ x + z.2.2)

variable [Beacon] [Score] [Registry]

namespace Dossier

open Score

abbrev θ (r : Dossier) := Beacon.beat r.k
abbrev age (r : Dossier) := Ramp.clock r.θ
abbrev rate (r : Dossier) := Ramp.rate r.θ

/-- Total gauge parameters on the session. -/
def helm (r : Dossier) (t : Tm) : CFrame3 :=
  (r.θ.ell, r.θ.spin, Registry.T r.k t)

/-- Regular part of effective velocity variation. -/
def regular (r : Dossier) (t : Tm) : FieldsAt :=
  r.k t + r.age t.col • H' t + r.rate t.col • H t

/-- Effective nominal velocity, on slot units. -/
def velocity (r : Dossier) (t : Tm) (y : AsymptoticVector3) : AsymptoticVector3 :=
  evalWide (H t) y + screen r.f t y

/-- Effective variation (includes clock changes and pose variation). -/
def variation (r : Dossier) (t : Tm) (y : AsymptoticVector3) : AsymptoticVector3 :=
  evalWide (r.regular t) y + screen r.w t y + swing (r.pose t) (screen r.f t) y

/-- Prices and receipts for the dossier. -/
structure Sound [Tests.Cuts] [Capacity] [Scheme] (r : Dossier) : Prop where
  k : ‖r.k‖ ≤ stepFee 696
  pose : ‖r.pose‖ ≤ stepFee 696
  row : EqOn r.pose r.helm row
  nominal : ClearShell r.f
  probe : ClearShell r.w
  covers : Tests.ti.col - Tests.margin.col ≤ r.s.strong
  echo : ∀ x : AsymptoticVector3, ‖x‖ = ‖innerRing‖ → ∃ g, LowEcho r.s (fun t => screen r.f t x) g
  luff : Luff (screen r.f)

/-- Exact local weather equations. -/
structure Facing (r : Dossier) (u : Altimeter) : Prop where
  ok : u.Ok
  base : ∀ t ∈ Hyper.colRange times, ∀ x ∈ room,
    r.velocity t (ofSide x) = rSide • u.velocity x t
  probe : ∀ t ∈ Hyper.colRange times, ∀ x ∈ room,
    r.variation t (ofSide x) = rSide • u.variation x t

end Dossier

variable [Tests.Cuts] [Capacity] [Scheme]

open MaterialKernel ShellMeasurement

/-- Main local recovery theorem (proved in `Periscope`). A null
signal for our associated motion yields tight weak bounds, both on
the incident variation (after registration) and on a functional of
the emitted variation (evaluation on the shell). See `ShellMeasurement.Recovered`. -/
class Periscope : Prop where
  examine (r : Dossier) (good : r.Sound) :
    ∃ u l, r.Facing u ∧ u.Booked Scheme.draft.chart r.rate l ∧
      (∀ t ∈ times, ∀ z ∈ a.domain, out (l.X t z) ∈ room) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ m : Motion, ∃ ψ, Mirrors ε m l ψ ∧ Controls a m ∧ Illuminates a m ∧
          (∀ v h, NullSignal a m v h → Recovered r.k r.w)

end

/-! ## Working range for sounding -/

section

lemma reading_times : Anchor.dawn ⊆ times :=
  Icc_subset_Icc (approach_turn.le.trans (by norm_num [tTurn])) reset_pack.le

lemma reading_sw : Anchor.dawn ⊆ swTime :=
  Icc_subset_Icc (by norm_num [tTurn]) (reset_pack.le.trans watch.pack_back.le)

open Hyper

omit p in
lemma colRange_sub {A B : Set 𝓡} (h : A ⊆ B) : colRange A ⊆ colRange B :=
  fun _ ht => ⟨ht.1, h ht.2⟩

lemma times_harbour : colRange times ⊆ harbour :=
  colRange_sub (Icc_subset_Icc load_lt_approach.le watch.pack_back.le)

lemma harbour_day : harbour ⊆ Ico 0 1 := by
  rintro t ⟨hm, hl, hr⟩
  have hz : (0 : Hyper ℝ).ProjectsTo 0 := by simpa using projectsTo_natCast 0
  exact ⟨(hz.lt hm.represents (watch.load_pos.trans_le hl)).le,
    hm.represents.lt Age.projectsTo_one (hr.trans_lt watch.back_one)⟩

omit p in
lemma day_life : Ico 0 1 ⊆ Age.life := Ico_subset_Ico_right Age.good.one_lt_last.le

lemma times_day : colRange times ⊆ Ico 0 1 := times_harbour.trans harbour_day

lemma times_life : colRange times ⊆ Age.life := times_day.trans day_life

variable [FarApart]

variable {s : Stops} {i : Bool}

lemma span_beats : (win s i).span ⊆ Ioo 0.102 0.30 := by
  rw [span]
  have h : full < 0.30 := sub_lt_self _ (by tfast)
  exact fun _ ht => ⟨lt_of_lt_of_le (by norm_num [start]) ht.1,
    ht.2.trans_lt ((s.stop_le i).trans_lt h)⟩

lemma span_read : (win s i).span ⊆ Anchor.dawn :=
  span_beats.trans Ioo_subset_Icc_self

lemma span_stamp : colRange (win s i).span ⊆ stamp :=
  fun _ ht => ⟨((projectsTo_ofScientific ..).lt ht.1.represents (span_beats ht.2).1).le,
    (times_life (colRange_sub (span_times s i) ht)).2⟩

def openBuf (s : Stops) (i : Bool) :=
  Ioo (start - guardTime) (s.stop i + guardTime)

omit [FarApart] in
lemma open_sub : openBuf s i ⊆ buffer s true :=
  Ioo_subset_Icc_self.trans (buffer_full s i)

lemma span_open : (win s i).span ⊆ openBuf s i := by
  rw [span]
  exact fun _ ht => ⟨(sub_lt_self _ guard_pos).trans_le ht.1,
    ht.2.trans_lt (lt_add_of_pos_right _ guard_pos)⟩

lemma buffer_nhd {t} (ht : t ∈ (win s i).span) : buffer s true ∈ 𝓝 t :=
  Filter.mem_of_superset (isOpen_Ioo.mem_nhds (span_open ht)) open_sub

/-! ### Moving between scales -/

variable [HarmColShift]

lemma eval_onDeck (u) (x : AsymptoticVector3) :
    ceval (onDeck u) (rSide⁻¹ • x) = evalWide u x :=
  ceval_rescale _ Rc (r := rSide) (by tfast) _

/-! ### Operational regularity -/

open Scheme

section
variable [Capacity] [Scheme] [Sized]

omit [HarmColShift] in
lemma draft_swift (s) : Swift s draft.wave :=
  Sized.offers.swift Sized.sound.good rfl Sized.sound.drives s

omit [HarmColShift] in
lemma broad_reg (s) : RegularOn broad (buffer s true) :=
  (draft_swift s).reg.clm _

lemma broad_jet {t} (ht : t ∈ buffer s true) :
    JetBound swiftDirections broad t (e 170) :=
  (((draft_swift s).jet _ ht).clm (ccut (p.K 1070))).mono
    (by trop [norm_ccut_le Capacity.degree (p.K 1070)])

lemma broad'_jet {t} (ht : t ∈ buffer s true) :
    JetBound swiftDirections broad' t seed :=
  ((broad_jet ht).dirDerivWithin_of_ball_subset (Real.exp_pos _)
    (fun _ h => mem_closedBall_zero_iff.mp h) 1).mono (by trop [])

end

variable [NominalLaunch.Main] [BufferedCylinder.Signal] [FrameRegistration.Anchor] [Anchor.Foreshadow]

omit [HarmColShift] [FarApart] in
lemma thin_regular : Regular thin :=
  (Anchor.Foreshadow.reg.clm (cscale rm)).clm (ccut (p.K 1070))

lemma thin_jet (t) :
    JetBound cheap thin t seed :=
  (((Anchor.Foreshadow.jet t).clm (cscale rm)).clm (ccut (p.K 1070))).mono
    (by trop [norm_ccut_le 2 (p.K 1070), norm_cscale_le 2 rm])

omit [HarmColShift] [FarApart] in
lemma thin'_regular : Regular thin' :=
  thin_regular.cd uniqueDiffOn_univ _

lemma thin'_jet (t) :
    JetBound cheap thin' t old :=
  ((thin_jet t).dirDerivWithin_of_ball_subset (inv_pos.mpr (Real.exp_pos _))
    (fun _ h => mem_closedBall_zero_iff.mp h) 1).mono (by trop [])

end

/-!
## Gauge in slot coordinates

After sampling we have a single comparison gauge in both windows.
Here are its parameters in *slot* coordinates, with clock sign
chosen as in registration.

Three levels of estimates:

* high accuracy (`fleck` etc.);
* costs between original `seed`, weak aperture allowance, and final
  allowance `budget`;
* `fine` window-dependent rates. The high accuracy more than covers
  these; the allowance costs are tiny on the scale of the exponents
  (`room_below`).
-/

section

section Fees

abbrev budget := stepFee 899.95

variable [FarApart]

lemma room_below (i) : budget ≤ fine i (-1e-6) := by
  cases i <;> simp only [fine, gain, Bool.false_eq_true, ↓reduceIte] <;> tfast

lemma room_above (i) : SensingAperture.V (-1.19) ≤ fine i 1 := by
  cases i <;> simp only [fine, gain, Bool.false_eq_true, ↓reduceIte] <;> tfast

end Fees

def poseOf (θ : Θ) (z : AsymptoticVector3) : CFrame3 := (θ.ell, θ.spin, z)

/-- Change spatial scale on a frame. -/
def atRadius (ρ : 𝓡) : CFrame3 →L[𝓡] CFrame3 where
  toFun z := (z.1, z.2.1, ρ⁻¹ • z.2.2)
  map_add' _ _ := by dsimp; rw [smul_add]
  map_smul' _ _ := by dsimp; rw [smul_comm]

def pureShift (ρ : 𝓡) : AsymptoticVector3 →L[𝓡] CFrame3 where
  toFun v := (0, 0, ρ⁻¹ • v)
  map_add' _ _ := by simp
  map_smul' _ _ := by rw [smul_comm]; simp

section

omit p

lemma atRadius_apply (ρ z) : atRadius ρ z = (z.1, z.2.1, ρ⁻¹ • z.2.2) := rfl

lemma pureShift_apply (ρ v) : pureShift ρ v = (0, 0, ρ⁻¹ • v) := rfl

@[scoped trop_rule] lemma atRadius_cost (ρ) : ‖atRadius ρ‖ ≤ max 1 ‖ρ⁻¹‖ :=
  ((atRadius ρ).opNorm_le_bound (by positivity) fun z => by rw [atRadius_apply]; trop [])

@[scoped trop_rule] lemma pureShift_cost (ρ) : ‖pureShift ρ‖ ≤ ‖ρ⁻¹‖ :=
  ((pureShift ρ).opNorm_le_bound (by positivity) fun v => by rw [pureShift_apply]; trop [])

end

/-- Comparison gauge. Translation datum inside `θ` unused. -/
structure Compass where
  θ : Θ
  T : 𝓡 → AsymptoticVector3

namespace Compass

abbrev q (c : Compass) := c.θ.q
abbrev rate (c : Compass) := 2 * c.θ.lam

def T' (c : Compass) := dirDerivWithin univ (1 : 𝓡) c.T

def frame (c : Compass) (t) := poseOf c.θ (c.T t)

structure Fair [FarApart] (c : Compass) (s : Stops) : Prop where
  shape : ‖c.θ‖ ≤ budget
  reg : Regular c.T
  position : ∀ i, ∀ t ∈ (win s i).span, ‖c.T t‖ ≤ budget
  velocity : ∀ i, ∀ t ∈ (win s i).span, ‖c.T' t‖ ≤ budget

end Compass

section Prices

variable [FarApart] {s : Stops} {i : Bool}

lemma dirs_cheap : (win s i).dirs ⊆ cheap :=
  fun _ hv => le_trans hv (by change Real.exp (-4 / 5 * p.S 195) ≤ (Real.exp (p.S 207))⁻¹; tfast)

lemma dirs_unit : (win s i).dirs ⊆ {v | ‖v‖ ≤ 1} :=
  fun _ h => le_trans (dirs_cheap h) (by change (Real.exp (p.S 207))⁻¹ ≤ 1; tfast)

lemma time_cost {t} (h : t ∈ (win s i).span) : ‖t‖ ≤ 1 :=
  times_norm (span_times _ _ h)

lemma rate_cost (s i) : (win s i).rate ≤ budget := by
  change Real.exp (4 / 5 * p.S 195) ≤ _
  tfast

variable {c : Compass}

lemma Compass.Fair.reg' (h : c.Fair s) : Regular c.T' :=
  h.reg.cd uniqueDiffOn_univ _

lemma Compass.Fair.rate (h : c.Fair s) : ‖c.rate‖ ≤ budget := by
  trop [h.shape]

lemma Compass.Fair.clock (h : c.Fair s) {t} (ht : t ∈ (win s i).span) :
    ‖c.q t‖ ≤ budget := by
  unfold Compass.q Θ.q
  trop [h.shape, time_cost ht]

lemma Compass.Fair.frame (h : c.Fair s) {t} (ht : t ∈ (win s i).span) :
    ‖c.frame t‖ ≤ budget := by
  unfold Compass.frame poseOf Θ.ell
  trop [h.shape, h.position i t ht]

lemma Compass.Fair.regular_frame (h : c.Fair s) : Regular c.frame :=
  (RegularOn.const _).prod ((RegularOn.const _).prod h.reg)

end Prices

omit p in
lemma Compass.regular_q (c : Compass) : Regular c.q :=
  ((RegularOn.const _).mul .id).add (.const _)

lemma Dossier.regular_age [Beacon] (r : Dossier) :
    Regular r.age := Ramp.reg r.θ

lemma Dossier.regular_rate [Beacon] (r : Dossier) :
    Regular r.rate := r.regular_age.cd uniqueDiffOn_univ _

variable [FarApart] [Capacity] [Scheme]
variable [Tests.Cuts] [Beacon] [Registry]

namespace Dossier.Sound

variable {r : Dossier} (h : r.Sound)
include h

private lemma slim {t} (ht : t ≤ 1) : Thin r.k t (stepFee 696) := by
  intro u hu
  refine (MCad.norm_ii_le fun v _ => (MCad.norm_apply_le _ v).trans h.k).trans ?_
  rw [sub_zero]
  apply mul_le_of_le_one_left (Real.exp_nonneg _)
  exact gap_upper ((show (-1 : 𝓡) ≤ 0 from neg_nonpos.mpr zero_le_one).trans hu.1)
    (hu.2.trans ht)

lemma shape [Beacon.Price] : ‖r.θ‖ ≤ seed :=
  (Beacon.Price.price (h.slim (by norm_num))).trans (by tfast)

lemma translation [FrameRegistration.Anchor] [Score] [Registry.Law] {i}
    {t} (ht : t ∈ Hyper.colRange (win r.s i).span) :
    ‖Registry.T r.k t‖ ≤ seed := by
  have high : (1 : 𝓡) ∈ Icc 0.12 Age.C.last :=
    ⟨by norm_num, Age.C.good.one_lt_last.le⟩
  have now := times_unit (span_times _ _ ht.2)
  exact (Registry.Law.pin high (h.slim le_rfl) t (span_stamp ht) now.2).T.trans (by tfast)

variable [Beacon.Price] {t : 𝓡}

lemma clocks (ht : ‖t‖ ≤ 1) :
    JetBound {v | ‖v‖ ≤ 1} r.age t seed ∧ JetBound {v | ‖v‖ ≤ 1} r.rate t seed := by
  have j : JetBound {v | ‖v‖ ≤ 1} r.age t seed :=
    (Ramp.jet ..).mono (by trop [ht, h.shape])
  refine ⟨j, ?_⟩
  simpa using! j.dirDerivWithin_of_ball_subset zero_lt_one (fun _ h => mem_closedBall_zero_iff.mp h) 1

lemma age (ht : t ∈ times) : ‖r.age t‖ ≤ seed := (h.clocks (times_norm ht)).1.norm

lemma rate (ht : t ∈ times) : ‖r.rate t‖ ≤ seed := (h.clocks (times_norm ht)).2.norm

attribute [local trop_rule] MCad.norm_apply_le
lemma regular [Score] [Score.Valid] {u : Tm} (hu : ‖u.col‖ ≤ 1) :
    ‖r.regular u‖ ≤ stepFee 899.01 := by
  unfold Dossier.regular
  trop [h.k, (h.clocks hu).1.norm, (h.clocks hu).2.norm, Score.Valid.H_norm, Score.Valid.H'_norm]

end Dossier.Sound

end

/-!
## The transcript

A pair of velocity jets: regular at the wide radius of the incident
port, exterior at a somewhat smaller shell than the aperture. We will
use three entries:

* `model`: the smooth stand-in for the nominal raw velocity;
* `variation`: effective probe, using actual jets;
* `adjustment`: **model**-based correction to the probe, due to
  moving with the clock and to gauging.

We read the sum variation + adjustment, shrunk to aperture radius.

Here and throughout, normalizations of the jets mean changing the
length unit for position, *not* for velocity. The gauges themselves
always use slot lengths except where explicitly adjusted (`atRadius`).
-/

/-- Our `Chord`: specialize the regular jet to port degree. In our
calculations keep `FieldsAt` for regular and write out the
`Col (VJet ...)` for exterior (helps also with defeq cost). -/
abbrev PortChord (d : ℕ) := FieldsAt × Col (VJet d)

abbrev Low := PortChord (p.K 1070)
abbrev Raised := PortChord (p.K 1070 + 1)
abbrev raise := ccut (d := p.K 1070) (p.K 1070 + 1)
abbrev reel {d} : Col (VJet d) →L[𝓡] Col (VJet d) := cscaleOut (rSide / innerRing)

/-- Evaluation in slot coordinates. -/
def outerWide {d} (j : Col (VJet d)) (x : AsymptoticVector3) := couter j (innerRing⁻¹ • x)
def listen {d} (u : PortChord d) (x : AsymptoticVector3) :=
  evalWide u.1 x + outerWide u.2 x

/-- Price while fitting. -/
abbrev yarn := stepFee 899.1

open Hyper

/-- Jet from the chamber field, good after shrinking to the side shell. -/
structure Fit (f : CapsuleExposure.Fax.X) (j : Tm → Col (VJet (p.K 1070))) : Prop where
  channel : Channel times j
  bound : ∀ t ∈ colRange times, ‖j t‖ ≤ yarn
  accuracy : ∀ t ∈ colRange times, ∀ x, ‖x‖ = ‖rSide‖ →
    JetBound sideDisk (screen f t - outerWide (j t)) x fleck

/-- Exterior jets of the field, its variation, and the smooth stand-in. -/
structure Transcript where
  nominal : Tm → Col (VJet (p.K 1070))
  probe : Tm → Col (VJet (p.K 1070))
  echo : 𝓡 → Col (VJet (p.K 1070))

namespace Transcript

def echo' (u : Transcript) := dirDerivWithin univ (1 : 𝓡) u.echo

variable [FarApart]

/-- Transcript fits correctly; stand-in gives the right nominal field. -/
structure Apt (u : Transcript) (r : Dossier) : Prop where
  nominal : Fit r.f u.nominal
  probe : Fit r.w u.probe
  reg : Regular u.echo
  jet : ∀ i, ∀ t ∈ buffer r.s i, JetBound (win r.s i).dirs u.echo t yarn
  close : ∀ i, ∀ t ∈ colRange (buffer r.s i), ‖u.nominal t - u.echo t.col‖ ≤ fine i 1.01

lemma Apt.echo'_bound {u r} (a : Apt u r) {i t} (ht : t ∈ buffer r.s i) :
    ‖u.echo' t‖ ≤ old :=
  ((a.jet i _ ht).dirDerivWithin_of_ball_subset (Real.exp_pos _)
    (fun _ h => mem_closedBall_zero_iff.mp h) 1).norm.trans (by
      change ‖(1 : 𝓡)‖ * (yarn / Real.exp (-4 / 5 * p.S 195)) ≤ _
      tfast)

variable [Beacon] [Capacity] [Scheme] [Score]

def promote (j : Low) : Raised := (j.1, raise j.2)

def model (u : Transcript) (t : 𝓡) : Low := (broad t, u.echo t)

def slope (u : Transcript) (t : 𝓡) : Low := (broad' t, u.echo' t)

/-- Gauge derivative, including translational velocity. -/
def drift (z : CFrame3) (v : AsymptoticVector3) (j : Low) : Raised :=
  (cgen (atRadius Rc z) j.1 + cconstant _ v,
    cgenOut (atRadius innerRing z) j.2)

def variation (u : Transcript) (r : Dossier) (t : Tm) : Raised :=
  (r.regular t, raise (u.probe t) + cgenOut (atRadius innerRing (r.pose t)) (u.nominal t))

def adjustment (u : Transcript) (r : Dossier) (c : Compass) (t : 𝓡) : Raised :=
  (c.q t - r.age t) • promote (u.slope t) + (c.rate - r.rate t) • promote (u.model t) -
    drift (c.frame t) (c.T' t) (u.model t)

def adjusted (u : Transcript) (r : Dossier) (c : Compass) (t : Tm) : Raised :=
  shrink (u.variation r t + u.adjustment r c t.col)

/-- Weak reading of the continued velocity discrepancy. -/
structure Hears (u : Transcript) (r : Dossier)
    (c : Compass) (i : Bool) : Prop extends c.Fair r.s where
  weak : Soft (win r.s i) (u.adjusted r c) (fine i 0.977)

end Transcript

variable [FarApart] [HarmColShift]

lemma norm_reel (d) : ‖reel (d := d)‖ ≤ 1 :=
  norm_cscaleOut_le_one (by tfast) _

lemma norm_shrink (d e) : ‖shrink (d := d) (e := e)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  change max ‖cscale (rSide / Rc) x.1‖ ‖reel x.2‖ ≤ _
  trop [norm_cscale_le_one (r := rSide / Rc) (by tfast) d, norm_reel e]

lemma outer_reel {d} (j : Col (VJet d)) (x) :
    couter (reel j) (rSide⁻¹ • x) = outerWide j x := by
  rw [reel, couter_cscaleOut _ (by tfast), smul_smul,
    div_eq_mul_inv, mul_comm rSide, mul_assoc, mul_inv_cancel₀ (by tfast), mul_one]
  rfl

lemma shrink_listen {d} (u : PortChord d) (x) :
    play (shrink u) (rSide⁻¹ • x) = listen u x :=
  congrArg₂ _ (eval_onDeck _ _) (outer_reel _ _)

end BeaconRegistration
end StableCascade

end

end OAI.MathematicalPhysics.NavierStokes

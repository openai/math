module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Loom.Passage
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LocalProgram.LocalPressureScripts
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Apt.Show
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Relay.Helm.Roster
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.Correction
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PressureLaw.BillsOnJetOnlyBoxes

/-!
# Realization by the aperture kernel

Produce the pressure poster, then match its law to the echo
program played through the slots.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace PressureFeedback.ShearAmplifier.Loom

open Analysis.AsymptoticField Set
open scoped FastCol
open KernelSynthesis LocalProgram PressureLaw Sharp Cadence
open BufferedCylinder (Day Hall)
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastMatrix

section
open Stripe
variable [Scale] [Params] [Switch] [Kit] [Stripe]

lemma mark_unique [Striped] {j k z} (a : mark j z ≠ 0) (b : mark k z ≠ 0) : j = k :=
  Striped.apart (ne_zero_of_eq_one (Striped.full j z a)) (ne_zero_of_eq_one (Striped.full k z b))

end

section
open Releases Canvas Passage

/-!
## Produce the poster

In the poster on a station, each branch stress is a scalar times
the actor stream. Before marking: reading through time against
the sensor stream scaled by the book coefficient, plus any pin
writing. The streams have prices well within the booth budget,
including spatial jets on the suffix.
-/

section
variable [Scale] {a b : 𝓡} {m S : 𝓡 → AsymptoticMatrix3}

lemma pair_contract (a b) (m S : 𝓡 → AsymptoticMatrix3) :
    Stroke.pair a b m S = intervalIntegral a b (fun t => contract (S t) (m t)) :=
  intervalIntegral_congr fun t _ => contract_comm (m t) (S t)

lemma pair_scale (hm : NearlyInternalOn m (uIcc a b)) (hS : NearlyInternalOn S (uIcc a b)) (c : 𝓡) :
    Stroke.pair a b m (c • S) = c * Stroke.pair a b m S := by
  rw [pair_contract, pair_contract, ← intervalIntegral_const_mul]
  · exact intervalIntegral_congr fun _ _ => smul_contract ..
  · exact (hS.transpose.matMul hm).trace

end

section
variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]

@[expose] public section

namespace Installation

/-- Time-independent factor on a stream. -/
def level (h : Bool) (i : Port) := if h then bin i else (book i).coeff

def ink (h : Bool) (i : Port) (j : CueNo) (p : Event) : AsymptoticMatrix3 :=
  level h i j p.2 • stream h i j p.2 0 p.1

end Installation

variable [Stripe]

/-- Post the marked kernels. -/
def poster : Poster CueNo Switch.σ where
  mark := Stripe.mark
  booth i :=
    { sensor := Installation.ink false i
      actor := Installation.ink true i
      pin := (book i).pin }

/-- At a label. -/
def castAt (i : Port) (x : AsymptoticVector3) : Cast CueNo where
  sensor j t := (poster.booth i).sensor j (t, x)
  actor j t := (poster.booth i).actor j (t, x)

/-- Replay law. The local scripts are well-priced, and before marking,
give the branch test readouts. -/
class Running [Terminal] [Canvas] [Apt.Sponsor] [FinalInsertion.Collars] : Prop where
  native (β) : Apt.Sponsor.native β = poster.law onset (Switch.signal β)
  marked : poster.Marked
  booth (i) : (poster.booth i).OK stage onset afterAt i
  testimony (i) : ∀ x ∈ (chart i).U,
    (castAt i x).Testimony (chart i) x afterAt (book i) (oracle i)

end

namespace Installation
-- Work under common stage hypotheses.
open scoped Estimates

variable [Terminal]
variable [Lights] [Commissioned]
variable [HarmonicTransfer.FarApart] [GridOK] [BufferedCylinder.Dates]
variable [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice]
variable [Audience] [Terminal.Listening]
variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
variable [FinalInsertion.Haul.Shipper]
variable [Cell.BatteryTheory] [Cell.FamilyTheory]
variable [Cell.VelocityTheory]
variable [FinalInsertion.Opened] [FinalInsertion.Location]
variable [Canvas] [Framed]
variable [Album]

omit [BufferedCylinder.Day] [Hall] [Cadence.Act] [Encore] [Material.Farm]
    [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
    [Screen] [Switch] [Kit] [Releases] [Terminal] [Lights] [Commissioned] [GridOK]
    [BufferedCylinder.Dates] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice]
    [Audience] [Terminal.Listening] [FinalInsertion.Room] [FinalInsertion.Stage]
    [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting]
    [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory] [Cell.FamilyTheory]
    [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location] [Canvas] [Framed]
    [Album] in
lemma narrow : roads ⊆ detailWidth := steps_subset (by tfast) (by tfast)

variable [Planned] [Terminal.Law] [Stripe] (h : Bool) (i : Port)

abbrev patch := Box.jet (U i) roads

omit [Terminal] [Lights] [Commissioned] [GridOK] [BufferedCylinder.Dates]
    [FinalInsertion.StationLaw] [Audience] [Terminal.Listening] [FinalInsertion.Room]
    [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
    [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
    [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened]
    [FinalInsertion.Location] [Canvas] [Framed] [Album] [Planned] [Terminal.Law] [Stripe] in
lemma levels : Bill (patch i) (level h i) Book.budget := by
  cases h
  · exact (Notice.freight i).restrict (.jet Subset.rfl narrow)
  · exact ((Notice.mask i).mono (by tfast)).restrict (.jet Subset.rfl roads_show)

omit [Terminal] [Terminal.Listening] [Cell.BatteryTheory] [Cell.VelocityTheory] [Canvas]
    [Framed] [Album] [Planned] [Terminal.Law] [Stripe] in
lemma stored : Store (hall i) (ink h i) :=
  (Archive.static (i := i) (levels h i).store).joint.smul (store h i 0).joint

omit [Terminal] [Terminal.Listening] [Cell.VelocityTheory] [Canvas] [Framed] [Album] [Planned]
    [Terminal.Law] [Stripe] in
lemma page (j) {t} (ht : t ∈ hearing) :
    Tab (patch i) (fun x => stream h i j x 0 t) (cap 801.9) := by
  have d : DiscRegion 𝓡 (U i) roads :=
    steps_region fun _ hx _ hv => showStay hx (roads_show hv)
  have n := ((store h i 0).slice j).ni.comp ((NearlyInternalOn.const t).prod NearlyInternalOn.id)
    (fun x (hx : x ∈ U i) => ⟨(hear_late ht).1, hx⟩)
  exact Tab.jet_of_disc d n (Real.exp_pos _).le
    (fun x hx v hv => disc h ⟨i, j, x, hx, v, hv⟩ 0 t ht)
    (fun _ hx => price h j hx ht)

omit [Terminal] [Terminal.Listening] [Cell.VelocityTheory] [Canvas] [Framed] [Album] [Planned]
    [Terminal.Law] [Stripe] in
lemma billed : Bill (LocalProgram.cut stage afterAt i) (ink h i) (cost 802) := by
  have o := Foundation.open_stage.prod (FinalInsertion.StationLaw.openU (station i)).isOpen
  refine ⟨stored h i, fun j => ?_⟩
  have r := (stored h i).slice j
  refine Tab.of_drum r (Real.exp_pos _).le ?_
  rintro ⟨t, x⟩ hx (ht : t ∈ hearing)
  have slice : Tab (patch i) (fun y => ink h i j (t, y)) (cost 802) :=
    (((levels h i).tab j).smul (page h i j ht)).mono (by tfast)
  exact .of_spatial (r.regAt (o.mem_nhds hx)) rfl (slice.pass x hx.2 trivial)

omit [Terminal] [Terminal.Listening] [Cell.VelocityTheory] [Canvas] [Framed] [Album] [Planned]
    [Terminal.Law] in
lemma booth_ok :
    (poster.booth i).OK stage onset afterAt i where
  sensor := billed false i
  actor := billed true i
  pin := ((Notice.pin i).restrict (.jet Subset.rfl narrow)).mono (by tfast)
  early j t ht x hx := by
    change ‖level false i j x • stream false i j x 0 t‖ ≤ _
    trop [((levels false i).tab j).jet_norm hx, Passage.early j hx ht]
  holds j _ _ x hx m :=
    le_trans (by norm_num) (Notice.collar i j x hx (smul_ne_zero_iff.mp m).1)
  order j t ht x hx m := by
    have hi : (aim i j x).time < t := halves true j 0 t ht (smul_ne_zero_iff.mp m).2
    exact ⟨(hand_mono (by norm_num)).trans_lt ((schedule j hx).1.trans_lt hi),
      fun s hs n =>
        lt_trans (halves false j 0 s hs (smul_ne_zero_iff.mp n).2) hi⟩

variable [Striped]

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [Screen]
  [Terminal] [Lights] [Commissioned] [FarApart] [GridOK] [BufferedCylinder.Dates]
  [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience] [Terminal.Listening]
  [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
  [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper]
  [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened]
  [FinalInsertion.Location] [Canvas] [Framed] [Album] [Planned] [Terminal.Law] in
lemma marked : poster.Marked where
  size := Striped.size
  bill := Striped.mark
  apart _ _ _ := mark_unique
  primitive := Striped.primitive

/-! ## Realization of the kernel -/

variable {i} {x : AsymptoticVector3}

omit [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds]
  [Screen] [Switch] [Kit] [Releases] [Terminal] [Lights] [Commissioned] [FinalInsertion.Collars]
  [FinalInsertion.StationLaw] [Notice] [Audience] [Terminal.Listening] [FinalInsertion.Room]
  [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker] [Apt.Recipe]
  [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper] [Cell.BatteryTheory]
  [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened] [FinalInsertion.Location]
  [Canvas] [Framed] [Album] [Planned] [Terminal.Law] [Stripe] [Striped] in
lemma span : PressureLaw.span ⊆ hearing :=
  Icc_subset_Icc_left (gateB_hand (by simp)).le

omit [Switch] [Kit] [Releases] [Terminal] [Commissioned] [FarApart] [GridOK]
  [BufferedCylinder.Dates] [FinalInsertion.Collars] [FinalInsertion.StationLaw] [Notice] [Audience]
  [Terminal.Listening] [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Broadcast] [Apt.Casting] [FinalInsertion.Haul.Shipper]
  [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] [FinalInsertion.Opened]
  [FinalInsertion.Location] [Framed] [Album] [Planned] [Terminal.Law] [Stripe] [Striped] in
private lemma of_store {J : Type} [Index J] {f : J → Event → AsymptoticMatrix3}
    (s : Store (hall i) f) (hx : x ∈ U i)
    (p : ∀ j, ∀ t ∈ PressureLaw.span, f j (t, x) *ᵥ ((chart i).axes (t, x)).d = 0) :
    Cast.Side (chart i) x afterAt (fun j t => f j (t, x)) :=
  ⟨s.idx.ni.comp (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.prod (.const x)))
    (fun _ hp => ⟨hp.1, (hear_late hp.2).1, hx⟩), p⟩

omit [Terminal] [Terminal.Listening] [Cell.BatteryTheory]
  [Album] [Planned] [Terminal.Law] [Stripe] [Striped] in
lemma side (hx : x ∈ U i) :
    Cast.Side (chart i) x afterAt (fun j t => ink h i j (t, x)) := by
  refine of_store (stored h i) hx ?_
  intro j t ht
  rw [Framed.axes i x ((Framed.region i).symm.subset hx) t (hear_tape i (span ht))]
  have e : (GramTriple.mount (e i) α).d = d i := mount_axis ..
  change (level h i j x • stream h i j x 0 t) *ᵥ
    ((scene i).N x t *ᵥ (GramTriple.mount (Sharp.e i) α).d) = 0
  rw [e]
  rw [Matrix.smul_mulVec, plane h j hx (span ht), smul_zero]

omit [Cell.BatteryTheory] [Stripe] [Striped] in
lemma read (hx : x ∈ U i) (j) {m} (p : Probe (chart i) afterAt m) :
    intervalIntegral afterAt finish (fun t => contract (ink h i j (t, x)) (m t)) =
      level h i j x * (book i).read (chart i) x (oracle i) j h m := by
  have t := (uIcc_of_le gate_lt.le).subset
  rw [← stream_read h j hx p, ← pair_scale (p.ni.mono (t.trans (hear_tape i)))
    ((hear_ni h j hx 0).mono t), pair_contract]
  rfl

lemma installed : ∃ _ : Apt.Sponsor, Running := by
  let : Apt.Sponsor := ⟨fun β => poster.law onset (Switch.signal β)⟩
  exact ⟨inferInstance, {
    native := fun _ => rfl
    marked := marked
    booth := booth_ok
    testimony := fun i x hx => by
      have u := (Framed.region i).subset hx
      refine ⟨side false u, side true u, fun j _ p => read false u j p, ?_⟩
      intro j r m p
      have hi : level true i j x = 1 := (Notice.active i j x u r).1
      exact (read true u j p).trans (by rw [hi, one_mul])
  }⟩

end Installation
end

public theorem booth [Cell.BatteryTheory] [Cell.FamilyTheory]
    [Cell.VelocityTheory] :
    WStep (HarmonicTransfer.FarApart GridOK FinalInsertion.Haul.Shipper
      BufferedCylinder.Dates Lights Commissioned
      FinalInsertion.StationLaw FinalInsertion.Opened FinalInsertion.Location Audience Notice
      Framed Planned Terminal.Listening Apt.Casting Terminal.Law Striped)
      (Apt.Sponsor : Running) := by
  filter_upwards
  intros
  exact Installation.installed

end
open Passage Releases Stripe Radiator
open FinalInsertion (Chosen Writer Room score)
open Relay (Helm)
open Relay.Helm (deck)
open NonlinearStack (Flight)

/-!
## Airing the poster by aperture playback

Part of the calculation in Paper III RF.e2 (signal term returned
to the pressure), using the amplitudes à la RM.s.

* Lay out density messages with **two** halves (sensor and
  actor) traveling through the slots on the writing branches.
* Root-level message rule gives the desired stress law. Pay the
  plan coefficient inside the sensing integral; keep the stripe mark
  outside. Blank where unfunded.
* On cue and window support, both messages go through the
  actual stroke passes (one retarded, one advanced), by plateau
  geometry.
* At the final slot: apply these messages to a test field.
  Check the result by sensing on one echo color (adding any
  pin payment), painting on the other, with antenna amplitudes.
  The angular window appears squared:
  that's the weight for the root message, normalized on average.

Step `airplay`.
-/

namespace Airing
-- Work under common stage hypotheses.

/-! ## Bypass through the two preparatory slots

Their apertures are not active in port lots, regardless of angle;
so any pass there returns its input stress. -/

section
wvariable FinalInsertion.QMandate FinalInsertion.Location
  FinalInsertion.Tuned FinalInsertion.StationLaw
variable {i : Port}

lemma bypass {z : Stop} (hx : z.1 ∈ U i) {k : Fin 17} (lo : k < 2)
    {b : Flight Room.world 16} (path : b.Path (score true))
    (F : Sharp.Path) (a) :
    EqOn F ((b.stroke k z).pass a F) stage := by
  have asleep : ¬ (score true).Active k z := by
    rintro ⟨a, h, nz⟩
    have Q := FinalInsertion.QMandate.occupy _ lo _ (Sharp.space i hx) _ h (fun a => nz (.inl a))
    obtain ⟨s, off, island⟩ := Q.2
    have e := FinalInsertion.StationLaw.unique island hx.2
    subst s; cases off
  have slot := path.slot (FinalInsertion.Tuned.ok true) k
  intro t ht
  have n : (b.stroke k z).n t = 0 :=
    (slot.dormant (x := z) (Sharp.space i hx) asleep
      (Sharp.hours.symm.subset ht)).2.2.2
  exact (Stroke.pass_idle n).symm

end

/-! ## Signal layout -/

variable [Scale] [Params]
variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
  [Material.Farm] [LaunchLabels.Address] [WindingPlacement.Interlude]
variable [FinalInsertion.InsertionBounds] [Screen]
variable [Switch] [Kit] [Releases]
variable [Stripe] [Radiator]

abbrev Message := Flight.Signal Relay.Index 16

def blank : Message := ⟨0, 0, 0, 0⟩

/-- KH node index: counts past the two prep slots; the root
message is repeated through both of them. -/
abbrev shift : Fin 17 → I := Apt.sinceQ

variable (i : Port) (j : CueNo) (x : AsymptoticVector3)

def cable (h : Bool) (k : Fin 17) :=
  Installation.level h i j x • stream h i j x (shift k)

def payment (β : Ports.Line) :=
  total fun k => (book i).pin j k x * Switch.signal β k

/-- The two density streams at each slot, with mark-and-pin
writing rule and squared window (wave pair). -/
def sent (β : Ports.Line) : Message where
  window θ := (Radiator.window θ) ^ 2
  listen := cable i j x false
  paint := cable i j x true
  write v := mark j (x 2) * (v + payment i j x β)

omit [Material.Farm] [LaunchLabels.Address]
  [WindingPlacement.Interlude] [Screen] [Stripe] [Radiator] in
lemma cable_last (h) :
    cable i j x h (Fin.last 16) =
      Installation.level h i j x • Quote.stress h i j x :=
  congrArg _ (end_slot h i j x)

def Idle (x : AsymptoticVector3) := ¬ ∃ i j, Cue i j x

def Scheduled (β) (s : AsymptoticVector3 → Message) :=
  ∀ x, (Idle x ∧ s x = blank) ∨ ∃ i j, Cue i j x ∧ s x = sent i j x β

omit [WindingPlacement.Interlude] [Screen] in
lemma schedule (β) : ∃ s, Scheduled β s := by
  have : ∀ x : AsymptoticVector3, ∃ m, Idle x ∧ m = blank ∨ ∃ i j, Cue i j x ∧ m = sent i j x β := by
    intro x
    by_cases h : ∃ i j, Cue i j x
    · obtain ⟨i, j, h⟩ := h
      exact ⟨_, Or.inr ⟨i, j, h, rfl⟩⟩
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
  exact Classical.skolem.mp this

variable {i j x}

variable [Helm] [VorticityClearance.Rough] [Helm.Fitted]

section

omit [LaunchLabels.Address] [WindingPlacement.Interlude] [FinalInsertion.InsertionBounds] [Screen] [Switch] [Kit] [Releases] [Stripe] [Radiator]

lemma d_start : deck.start = onset := Helm.Fitted.start
lemma d_stop : deck.stop = finish := Helm.Fitted.stop

lemma d_span : deck.span = playing := by
  change Icc deck.start deck.stop = _
  rw [d_start, d_stop]

end

/-! ## Root pressure law -/

variable [FinalInsertion.Room] [FinalInsertion.Stage] [FinalInsertion.Gates]
  [FinalInsertion.Marker] [Apt.Recipe] [Apt.Antenna] [Apt.Broadcast]
variable [Radiant] [FinalInsertion.StationLaw]
variable {β : Ports.Line} {s : AsymptoticVector3 → Message} {p : ℝ}

omit [WindingPlacement.Interlude] [Screen] in
/-- Reader density is already scaled: don't pull the coefficient
out here, as we are not requiring NI on arbitrary deformation tests. -/
lemma native [Striped] [Apt.Sponsor] [Terminal] [Canvas] [FinalInsertion.Collars] [Running]
    (M : Relay.Tx → AsymptoticMatrix3) (hs : Scheduled β s) (S)
    (h : ∀ x ∈ deck.W, ∀ t ∈ deck.span,
      S (t, x) = (Apt.picture β p s).ring deck x (fun u => M (u, x)) t) :
    Apt.Sponsor.native β M S := by
  rw [Helm.Fitted.W, d_span] at h
  rw [Running.native]
  have quiet {x} (hx : x ∈ yard 7.6) {t} (ht : t ∈ playing) (e : s x = blank) :
      S (t, x) = 0 := by
    rw [h x hx t ht]
    simp only [SeedResponse.Cinema.ring, Flight.Signal.play, Apt.picture, e, blank]
    rw [Pi.zero_apply, zero_smul, smul_zero]
  constructor
  · intro i x hx t ht j mark
    rcases hs x with ⟨idle, e⟩ | ⟨i', j', cue, e⟩
    · rw [quiet hx.1 ht e]
      have unused : ¬ (book i).Used j x := fun u => idle ⟨i, j, hx, mark, u⟩
      symm
      rw [Book.Used] at unused
      push Not at unused
      have nil : cable i j x false 0 = 0 := by
        unfold cable
        rw [show Installation.level false i j x = 0 from unused.1, zero_smul]
      unfold Booth.wave
      change (_ * (intervalIntegral _ _
        (fun u => contract (cable i j x false 0 u) _) + payment i j x β)) • _ = 0
      simp [nil, payment, unused.2, total_zero, contract]
    · have ii : i = i' := FinalInsertion.Station.port.inj
        (FinalInsertion.StationLaw.unique hx.2 cue.1.2)
      have jj : j = j' := mark_unique mark cue.2.1
      subst i'; subst j'
      rw [h _ hx.1 _ ht]
      simp only [SeedResponse.Cinema.ring, Flight.Signal.play, Apt.picture, d_start, d_stop, e, sent]
      rw [NonlinearStack.Masks.mean, Radiant.normalized, one_smul, pair_contract]; rfl
  · intro x hx t ht nz
    rcases hs x with ⟨_, e⟩ | ⟨i, j, cue, _⟩
    · exact (nz (quiet hx ht e)).elim
    · exact ⟨i, j, cue.1, cue.2.1⟩

/-! ## Gate -/

variable [FinalInsertion.Location]

omit [WindingPlacement.Interlude] [Screen] [Helm]
  [VorticityClearance.Rough] [Helm.Fitted] [Apt.Broadcast] in
lemma gate [Apt.Loud] (hs : Scheduled β s) (θ i a) (h : (x, θ) ∈ (score true).gate i a) :
    (s x).window (θ + a) = (s x).window θ := by
  rcases hs x with ⟨_, e⟩ | ⟨_, _, c, e⟩
  · rw [e]; rfl
  rw [e]
  change (Radiator.window _) ^ 2 = _
  congr 1
  rcases h with h | ⟨_, h⟩
  · rw [← (Radiant.amps c _).1, ← (Radiant.amps c _).1]
    exact Apt.Loud.plus.gated _ (Sharp.site (z := (x, θ)) c.1) i a h
  · apply Radiant.line
    intro k hk
    rw [Pi.add_apply, h k (ne_of_lt (hk.trans (by decide))), add_zero]

/-! ## Painting on base lines -/

open Apt.Broadcast

variable [Lights] [Commissioned] [HarmonicTransfer.FarApart] [GridOK] [BufferedCylinder.Dates]

omit [Switch] [Kit] [Releases] [Stripe] [Radiator] [Helm] [VorticityClearance.Rough]
    [Helm.Fitted] [Room] [FinalInsertion.Stage] [FinalInsertion.Gates] [FinalInsertion.Marker]
    [Apt.Recipe] [Apt.Antenna] [Apt.Broadcast] [Radiant] [FinalInsertion.StationLaw]
    [FinalInsertion.Location] [Commissioned] [FarApart] in
lemma sub : uIcc onset finish ⊆ stage :=
  playing_span.subset.trans Lights.watch

variable [FinalInsertion.Opened] [Apt.Casting] [Audience] [FinalInsertion.Collars] [Notice]
    [FinalInsertion.Haul.Shipper] [Cell.FamilyTheory]

omit [Radiator] [Helm] [VorticityClearance.Rough] [Helm.Fitted] [Apt.Antenna] [Radiant] in
lemma tensor_ni (c : Cue i j x) (h) :
    NearlyInternalOn (Quote.stress h i j x) (uIcc onset finish) := by
  rw [← end_slot]; exact (ni h j c.1 _).mono sub

omit [WindingPlacement.Interlude] [Screen] [Stripe] [Radiator] [Helm]
    [VorticityClearance.Rough] [Helm.Fitted] [Apt.Antenna] [Radiant]
    [FinalInsertion.StationLaw] [FinalInsertion.Location] [Lights] [Commissioned] [FarApart]
    [GridOK] [BufferedCylinder.Dates] [FinalInsertion.Opened] [Audience]
    [FinalInsertion.Collars] [Notice] [FinalInsertion.Haul.Shipper] [Cell.FamilyTheory] in
lemma colors {z} (g : Realized i j z) :
    EqOn ((film z).color (duo z).plus) (Quote.stress true i j z.1) stage ∧
      EqOn ((film z).color (duo z).minus) (Quote.stress false i j z.1) stage := by
  have e : roll 0 z = run i j z.1 := Prod.ext g.shots rfl
  have h := Apt.Casting.color i z g.world g.live g.label
  rw [e, g.focus] at h
  exact ⟨fun _ ht => h _ ht true, fun _ ht => h _ ht false⟩

/-- At the base on a two-angle line through u. -/
lemma paint (n : NearlyInternal β) (hs : Scheduled β s) (u : Stop)
    {M : Sharp.Path} (m : NearlyInternalOn M deck.span) {t} (ht : t ∈ stage) :
    let C := Apt.picture β p s
    let z := C.base u
    (C.plus z * C.listen deck z M) • (film z).color (duo z).plus t =
      (s u.1).window u.2 • (s u.1).play deck.start deck.stop Relay.last M t := by
  intro C z
  let x := u.1
  let θ := z.2
  change (C.plus z * C.listen deck z M) • _ =
    (s x).window u.2 • (s x).play deck.start deck.stop Relay.last M t
  rcases hs x with ⟨ho, blank⟩ | ⟨i, j, c, played⟩
  · -- No cue.
    have he := Radiant.idle ho θ
    have silent : C.minus z = 0 :=
      indicator_apply_eq_zero.mpr fun _ => he.1
    have d : C.actuator z = 0 :=
      indicator_apply_eq_zero.mpr fun _ => he.2 _
    rw [blank, SeedResponse.Cinema.listen, d, silent, zero_mul, add_zero, mul_zero, zero_smul]
    exact (zero_smul _ _).symm

  -- Two powers of the window from the two amplitudes.
  have f : (sent i j x β).window u.2 = (sent i j x β).window θ := by
    refine congrArg (· ^ 2) (Radiant.line ?_).symm
    intro a ha
    change Function.update (Function.update u.2 18 0) 17 0 a = _
    rw [Function.update_of_ne ha.ne, Function.update_of_ne (ne_of_lt (ha.trans (by decide)))]
  have hZ := Sharp.site (z := (x, θ)) c.1
  have a := Radiant.amps c θ
  have hp : C.plus z = Radiator.window θ :=
    (indicator_of_mem hZ _).trans a.1
  have hm : C.minus z =
      mark j (x 2) * Installation.level false i j x * Radiator.window θ :=
    (indicator_of_mem hZ _).trans a.2.1
  have hd : C.actuator z = mark j (x 2) * payment i j x β * Radiator.window θ :=
    (indicator_of_mem hZ _).trans (a.2.2 β n)
  rw [played, f, hp]
  simp only [Flight.Signal.play, sent]
  by_cases w : Radiator.window θ = 0
  · rw [w, zero_mul, zero_pow (by decide), zero_smul, zero_smul]

  -- Nonzero window: use the color match on the terminal
  -- through the full play span within the stage.
  have colors := colors (z := z) (Radiant.script c θ w)
  have read :
      Stroke.pair onset finish M ((C.film z).color (C.duo z).minus) =
        Stroke.pair onset finish M (Quote.stress false i j x) := by
    rw [pair_contract, pair_contract]
    exact intervalIntegral_congr fun u hu => congrArg (contract · (M u)) (colors.2 (sub hu))
  have one : Installation.level true i j x = 1 :=
    (Notice.active _ _ _ c.1 c.2.2).1
  rw [d_span, ← playing_span] at m
  rw [SeedResponse.Cinema.listen, hd, hm, d_start, d_stop, colors.1 ht, read,
    cable_last, cable_last, pair_scale m (tensor_ni c false), one, one_smul, smul_smul]
  refine congrArg (· • Quote.stress true i j x t) ?_
  ring

/-! ## Sending: plateaus of writing slots -/

variable [Apt.EdgeProfile] [Apt.Shelf] [Apt.Commissioned]
variable [Writer] [FinalInsertion.Radio] [Chosen] [Apt.Bound]

omit [Stripe] [Radiator] [Helm] [VorticityClearance.Rough] [Helm.Fitted] [Apt.Antenna]
    [Radiant] in
/-- Match the actual stroke with the prescribed one and pass
a scaled stream there. -/
lemma slot_pass {z} (r : Realized i j z) (k : Fin 14) (h : Bool) (c : 𝓡) :
    EqOn (c • stream h i j z.1 k.castSucc)
      ((Chosen.flight.stroke (Apt.slot k.castSucc) z).pass (edge h)
        (c • stream h i j z.1 k.succ)) stage := by
  obtain ⟨pcup, pm⟩ := Apt.chosen_slot k.castSucc
  rw [Flight.stroke, pcup, pm]
  have place := Apt.Commissioned.rehearsal k.castSucc i z r.label
  have e : flashAt i z.1 (roll Apt.strength z) k.castSucc = Long.clip i j z.1 k.castSucc :=
    flash_before i z.1 r.shots k
  dsimp only at place
  rw [e] at place
  have ha := Lights.watch (edge_mem h)
  rw [Passage.step]
  refine EqOn.trans ?_ (place.pass stage_ord ha _).symm
  exact ((Long.good j r.label k.castSucc).pass_scale (a := c) ha
    (ni h j r.label _) (fun _ _ => rfl)).symm

variable [FinalInsertion.Agreement] [FinalInsertion.Tuned] [FinalInsertion.QMandate]

lemma sends (hs : Scheduled β s) (x) :
    Chosen.flight.Sends deck.stop x (s x) := by
  rw [d_stop]
  rcases hs x with ⟨_, e⟩ | ⟨i, j, c, e⟩
  · rw [e]
    exact ⟨NearlyInternalOn.const _, NearlyInternalOn.const _, NearlyInternalOn.const _,
      fun _ n => (n rfl).elim, fun _ n => (n rfl).elim⟩
  rw [e]
  have w : Room.world.start = onset := FinalInsertion.Location.start
  have move (h : Bool)
      (θ) (nz : (Radiator.window θ) ^ 2 ≠ 0) (k : Fin 16) :
      EqOn (cable i j x h k.castSucc)
        ((Chosen.flight.stroke k.castSucc (x, θ)).pass (edge h) (cable i j x h k.succ))
        (uIcc onset finish) := by
    unfold cable
    refine EqOn.mono sub ?_
    by_cases lo : k.val < 2
    · have e : shift k.castSucc = shift k.succ := Fin.ext (by simp [shift, Apt.sinceQ]; omega)
      rw [e]
      exact bypass (k := k.castSucc) c.1 lo FinalInsertion.Agreement.path _ _
    have w : Radiator.window θ ≠ 0 := by intro e; simp [e] at nz
    let l : Fin 14 := ⟨k.val - 2, by omega⟩
    have b : k.castSucc = Apt.slot l.castSucc := Fin.ext
      (Nat.sub_add_cancel (show 2 ≤ k.val from not_lt.mp lo)).symm
    have el : shift k.castSucc = l.castSucc := rfl
    have er : shift k.succ = l.succ := Fin.ext (by simp [shift, Apt.sinceQ, l]; omega)
    rw [el, er, b]
    exact slot_pass (Radiant.script c θ w) l h _
  have listening (h : Bool) :
      NearlyInternalOn (cable i j x h (Fin.last 16)) (uIcc onset finish) := by
    rw [cable_last]
    exact (NearlyInternalOn.const _).smul (tensor_ni c h)
  constructor
  · exact Radiant.ni.pow 2
  · rw [w]; exact listening false
  · rw [w]; exact listening true
  · rw [w]; exact move false
  · rw [w]; exact move true

/-! ## Replay -/

variable [Striped] [Apt.Sponsor] [Terminal] [Canvas] [Running] [Apt.Loud]
variable [Helm.Aligned]

lemma aired : Apt.Airplay where
  matches_act {β _} play := by
    obtain ⟨s, hs⟩ := schedule β
    refine ⟨s, ⟨fun x _ => sends hs x,
      fun u _ M m _ _ t => paint play.reg.ni hs u m (Sharp.hours.subset t),
      fun _ _ => gate hs _, fun x hx => ?_⟩, fun M => native M hs⟩
    change (s x).window = _ ∧ (s x).listen = _ ∧ (s x).paint = _
    rcases hs x with ⟨_, e⟩ | ⟨_, _, c, _⟩
    · rw [e]; exact ⟨rfl, rfl, rfl⟩
    · exact (hx.2 (Helm.Aligned.lanes.symm.subset (Radiant.lane c))).elim

end Airing

public theorem airplay
    [Cell.BatteryTheory] [Cell.FamilyTheory] [Cell.VelocityTheory] :
    WStep (HarmonicTransfer.FarApart GridOK FinalInsertion.Haul.Shipper BufferedCylinder.Dates
      FinalInsertion.Location FinalInsertion.StationLaw
        FinalInsertion.QMandate FinalInsertion.Tuned FinalInsertion.Agreement
      Apt.Loud Apt.Commissioned Apt.Bound
      Helm.Fitted Helm.Aligned
      Lights Commissioned Notice Striped FinalInsertion.Opened
      Audience Apt.Casting Radiant Running)
      (: Apt.Airplay) := by
  filter_upwards
  intros
  exact Airing.aired

end PressureFeedback.ShearAmplifier.Loom

end

end OAI.MathematicalPhysics.NavierStokes

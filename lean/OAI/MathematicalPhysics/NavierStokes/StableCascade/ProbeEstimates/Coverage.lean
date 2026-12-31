module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.Playbill
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PortObservation.PortObservationStage
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AssayBounds.Moors
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Header
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Airspace.Clear
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Trend
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Activation.Exposure
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PressureCalendar.Chart
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ProbeEstimates.Slice


open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.IncompressibleFlow.Vorticity OAI.Analysis.VectorCalculus
open OAI.MathematicalPhysics.NavierStokes.PressureFeedback
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.ProbeEstimates

open Set Filter Topology
open scoped FastVector ContDiff

open Analysis.AsymptoticField Activation PortObservation Tests
open FrameRegistration (stepFee Tm)
open scoped FastCol

/-! ## Time -/

section

variable [Scale] [p : Params]

abbrev activated : Set Tm := Ico 0.18 Age.last
abbrev bowl := {x : AsymptoticVector3 | ‖x‖ < ‖HarmonicTransfer.Rc‖}

variable [Cuts]

/-- Through graph ascent (including earlier). -/
abbrev rise : Set Tm := Ico 0 ti

/-- From handoff on. -/
abbrev late : Set Tm := Ico ti Age.last

end

section

variable [Scale] {t : Tm}

lemma cavity_activated : cavity ⊆ activated := Ico_subset_Ico_left (by norm_num)

omit [Scale] in
lemma left_lt : left < 0.18 := by unfold left; norm_num

variable [p : Params]

lemma right_last : right < Age.last := right_one.trans Age.good.one_lt_last

lemma tail_right : AssayBounds.tail < right := by unfold AssayBounds.tail right; linarith [margin_pos]

variable [Cuts]

lemma G_late [Tests.Weight] [Weight.OK] (ht : t ∈ late) : G t ≤ stepFee 895 :=
  Weight.OK.late_le ((sub_le_self _ (mul_nonneg (by norm_num) margin_pos.le)).trans ht.1)

section
variable [Cuts.OK]

lemma tb_tail : tb < AssayBounds.tail := by unfold AssayBounds.tail; linarith [margin_pos, Cuts.OK.b]

lemma tv_one : tv < 1 := tv_right.trans right_one

lemma tv_last : tv < Age.last := tv_one.trans Age.good.one_lt_last

lemma ti_one : ti < 1 := ti_right.trans right_one

lemma ti_last : ti < Age.last := ti_lt_tv.trans tv_last

lemma late_life : late ⊆ Age.life := Ico_subset_Ico_left ti_pos.le

lemma cavity_late : cavity ⊆ late := Ico_subset_Ico_left ti_one.le

lemma late_activated : late ⊆ activated := Ico_subset_Ico_left ti_lower.le

omit p [Cuts.OK] in
lemma phases (ht : t ∈ Age.life) : t ∈ rise ∨ t ∈ late :=
  (lt_or_ge t ti).imp (fun h => ⟨ht.1, h⟩) (fun h => ⟨h, ht.2⟩)

end

end

/-! ## Covered tapes

We say which run, but we *only* care about it during activation.
The whole earlier prefix can be accounted for by a price.
-/

variable [Scale] [p : Params]

abbrev Wind := 𝓡 × AsymptoticVector3 → AsymptoticVector3

section
wvariable Cuts Weight Engine Script Main.Downbeat

/-- Tape produced by the burn. -/
def burned (x : FeedIn.X) := SmTime.trace (Engine.run.out x)
def spun (x d : FeedIn.X) := SmTime.trace (Engine.run.push x d)

/-- Base coverage. -/
structure Film (x : FeedIn.X) (b : Tape) : Prop where
  ok : Engine.run.Ok x
  runs : EqOn b (burned x) activated
  early : ∀ t ∈ Ico 0 0.18, ‖b t‖ ≤ Real.exp (- Expo.visc)

/-- A response to a metered probe at the cue `v`.
With a lit ticket we require the low weather light. With the high wind
we have a *visit* at `w` (through a gust), to use for late invitations. -/
structure Deal (y : Tape) (v : Cue) (lit : Prop) (w : Wind) : Prop where
  entry : ∃ x d, Engine.run.Ok x ∧ Tickles v d ∧ (lit → Light d.2.1.1) ∧
    (∃ g, AmbientField.Visit d.2.1.2 w g) ∧ EqOn y (spun x d) activated
  early : ∀ t ∈ Ico 0 0.18, G t * ‖y t‖ ≤ (stepFee 589)⁻¹

end

/-! ## Realizations -/

section
open PhysicalCascade

omit p in
lemma active_mem {t} :
    Hyper.mk t ∈ activated ↔ Ev i, t i ∈ R.window i := by
  rw [activated, mem_Ico, Age.last_eq, ← Hyper.std_ofScientific]
  transfer i
  rfl

lemma widen {b : PacketField} {s s'} {a c : ℝ} (h : PortObservation.Aperture b s a)
    (hs : s' ⊆ s) (le : a ≤ c) : PortObservation.Aperture b s' c where
  sup x hx := (h.sup x (hs hx)).trans le
  lip x hx y hy := (h.lip x (hs hx) y (hs hy)).trans
    (mul_le_mul_of_nonneg_right le (norm_nonneg _))

/-- Movie realization of a velocity tape. -/
def Projects (w : RepresentativeSequence R.Movie) (y : Tape) : Prop :=
  ∀ ⦃t⦄, Hyper.mk t ∈ activated →
    ∀ ⦃X x⦄, VRep X x →
      VRep (fun i => peek i (w i (t i)) (X i)) (SolX.evalLift (y (Hyper.mk t)) x)

lemma Projects.of_marks [Almanac] {w : RepresentativeSequence R.Movie}
    {f : ∀ i, R.Fax i} {y : CapsuleExposure.Fax.X}
    (h : Ev i, R.Marks i (w i) (f i)) (hf : Represents f y) :
    Projects w (SmTime.trace y) := by
  intro t ht X x hx
  refine (SolX.evalLift_represents (by decide) (SmTime.trace_at hf (t := Hyper.mk t) rfl) hx).congr ?_
  filter_upwards [h, active_mem.mp ht] with i h hi
  exact congrFun (h.box _ hi) _

lemma Projects.congr {w : RepresentativeSequence R.Movie} {y z : Tape}
    (h : Projects w y) (e : EqOn y z activated) : Projects w z := by
  intro t ht X x hx
  rw [← e ht]
  exact h ht hx

lemma Projects.price {w y t} (h : Projects w y) (ht : Hyper.mk t ∈ activated)
    {a : RepresentativeSequence ℝ} {A : 𝓡} (ha : Represents a A) {x}
    (hp : ∀ X, VRep X x →
      (Ev i, ‖peek i (w i (t i)) (X i)‖ ≤ a i)) :
    ‖SolX.evalLift (y (Hyper.mk t)) x‖ ≤ ‖A‖ := by
  obtain ⟨X, hx⟩ := VRep.exists_rep x
  simpa using (h ht hx).rep.norm_le_of_ev ha (hp X hx)

lemma Projects.lip {w y t} (h : Projects w y) (ht : Hyper.mk t ∈ activated)
    {a : RepresentativeSequence ℝ} {A : 𝓡} (ha : Represents a A) {x z}
    (hp : ∀ X Z, VRep X x → VRep Z z →
      (Ev i, ‖peek i (w i (t i)) (X i) - peek i (w i (t i)) (Z i)‖ ≤ a i * ‖X i - Z i‖)) :
    ‖SolX.evalLift (y (Hyper.mk t)) x - SolX.evalLift (y (Hyper.mk t)) z‖ ≤
      ‖A‖ * ‖x - z‖ := by
  obtain ⟨X, hx⟩ := VRep.exists_rep x
  obtain ⟨Z, hz⟩ := VRep.exists_rep z
  simpa only [norm_mul, norm_cmag, LinearIsometryEquiv.norm_map] using
    ((h ht hx).sub (h ht hz)).rep.norm_le_of_ev (ha.mul (hx.sub hz).rep.cmag) (hp X Z hx hz)

/-! ## Engravings of films and covered tapes -/

structure Negative (w : RepresentativeSequence R.Movie) (b : Tape) : Prop where
  projects : Projects w b
  smooth : Ev i, CxPer ∞ (AmbientField.P i) (w i) (R.life i)

wvariable Chronicle Passport Activation.Exposure

/-- Use authorization with chosen climate representatives; both
engravings and the ledger on those same representatives. -/
lemma official {g z x d v} {b y : PortObservation.Tape} {X D}
    (pass : Pass g z x) (hd : Tickles v d) (hX : Represents X x) (hD : Represents D d)
    (hb : EqOn b (burned x) activated) (hy : EqOn y (spun x d) activated) :
    ∃ w u, Engraving g v (Light d.2.1.1) (fun i => (D i).2.1.2) w u ∧
      Negative w b ∧ Negative u y ∧ ∃ o f k, Ledger X D 0 0 o w u f k := by
  have hz : Ev i, R.Slip i 0 := holds_of_all R.Slip.zero
  have h : Engine.run.At ⟨x, d⟩ _ := ⟨pass.ok, rfl⟩
  obtain ⟨w, u, f, k, book⟩ := Chronicle.record h hX hD (e := fun _ => 0) (j := fun _ => 0) hz hz
  refine ⟨w, u,
    Exposure.develop pass hd hX hD (e := fun _ => 0) (j := fun _ => 0)
      hz hz book.plays, ⟨?_, ?_⟩, ⟨?_, ?_⟩, _, _, _, book⟩
  · exact (Projects.of_marks (book.plays.mono fun _ p => p.marks) book.val).congr hb.symm
  · exact book.plays.mono fun _ p => p.sol.cx
  · exact (Projects.of_marks (book.plays.mono fun _ p => p.dmarks) book.vel).congr hy.symm
  · exact book.plays.mono fun _ p => p.sol.cx₁

lemma developed {v x d} {b y : Tape} (hx : Engine.run.Ok x) (hd : Tickles v d)
    (hb : EqOn b (burned x) activated) (hy : EqOn y (spun x d) activated) :
    ∃ g H w u, Represents H d.2.1.2 ∧ Engraving g v (Light d.2.1.1) H w u ∧
      Negative w b ∧ Negative u y := by
  obtain ⟨g, _, pass⟩ := (Passport.gate _).mp hx
  obtain ⟨X, hX⟩ := exists_represents x
  obtain ⟨D, hD⟩ := exists_represents d
  obtain ⟨_, _, engr, base, dot, _⟩ := official pass hd hX hD hb hy
  exact ⟨g, _, _, _, hD.snd.fst.snd, engr, base, dot⟩

end

/-! ## Rise and calendar contracts -/

/-- Nominal tape price. -/
def focusFee [Weight] (t : Tm) :=
  min (stepFee 540) (stepFee 540 / (AssayBounds.shadow * G t))

def Focus [Weight] (b : Tape) (s : Set Tm) : Prop :=
  ∀ t ∈ s, Aperture (b t) bowl (focusFee t)

section
variable [Weight]

abbrev tariff (t) := min (stepFee 520) (stepFee 894 * stepFee 520 / G t)
abbrev bargain (t) := (stepFee 588)⁻¹ / G t

structure Check (y : Tape) (bonus : Prop) (t : Tm) : Prop where
  gross : Aperture (y t) univ (tariff t)
  lit : bonus → ∀ x, ‖SolX.evalLift (y t) x‖ ≤ bargain t

wvariable Engine Script Cuts Main.Downbeat RegularStages.Trigger
open RegularStages (Trigger)

/-- Discount on well-lit cue and vacancy probes. -/
def Discount (v : Cue) (lit : Prop) : Prop :=
  lit ∧ (v = 0 ∨ ∃ u, ‖u‖ ≤ 1 ∧ v = Trigger.spark u)

/-- Prices through rise. -/
class Start : Prop where
  wages {y v lit w} : Deal y v lit w → ∀ t ∈ rise, Check y (Discount v lit) t
  focus {x b} : Film x b → Focus b rise

end

section

open AssayBounds ReturnCalibration

wvariable Cuts Weight Engine FrameRegistration.Score
  ReturnCalibration.Home Repinning.Base AmbientField.StageMaps

structure Rate (b p' : Tape) : Prop where
  aperture : ∀ t ∈ cavity, ∀ x ∈ bowl, ‖SolX.evalLift (p' t) x‖ ≤ stepFee 540
  taylor : ∃ L : ℝ, ∀ t ∈ cavity, ∀ u ∈ cavity,
    ‖b u - b t - (u.col - t.col) • p' t‖ ≤ L * ‖u.col - t.col‖ ^ 2

structure Keeps (x : FeedIn.X) (b : Tape) (p' : Tape) : Prop where
  focus : Focus b late
  rate : Rate b p'
  clock {f d} : Clock f d →
    let T := spun x (0, (AmbientField.trend f).2)
    EqOn T 0 cavityᶜ ∧ ∀ t ∈ cavity, T t = shift d t • p' t

/-- Nominal and rate tape from raw chronicle tests at home. -/
class Calendar : Prop where
  poses {x b} : Film x b → x.2 = env Home.address.1 → ∃ p', Keeps x b p'

end

/-! ## Late contract -/

section
open LayerGeneration PressureFeedback ChamberPackets VX Theater
open PressureFeedback.ChamberPackets.Cargo (Invitation emit)

abbrev changeFee := (stepFee 899)⁻¹

wvariable HarmonicTransfer.Guard.Rooms

/-- Close to the emission on all clear aperture sites. -/
structure Seen (Y : Tape) (t : Tm) (M : Wind) : Prop where
  reg : Regular (fun x => Cargo.emit M (t.col, x))
  accurate : ∀ x ∈ Airspace.space t.col, ‖SolX.evalLift (Y t) x - Cargo.emit M (t.col, x)‖ ≤ changeFee

wvariable Theater Relay.Helm Cuts Tests.Weight Engine Script
  Main.Downbeat LayerGeneration.View Spotlight FourierSynthesis.Machine

/-- Late accuracy and price, on an invitation. -/
class Kiosk : Prop where
  offer {y v lit i} : Deal y v lit (PressureCalendar.wind i) →
    Pitch v lit i → i.Valid scene → PressureCalendar.Faces scene i →
    ∃ ζ ∈ Icc 0 changeFee, ∃ M, i.Price scene ζ M ∧ ∀ t ∈ late, Seen y t M

end

/-! ## Locations -/

open LayerGeneration PressureFeedback ChamberPackets VX Theater

wvariable LayerGeneration.Premiere Main.Downbeat Cuts

/-- Phasing with the unindexed scale sequence and layer premiere. -/
class Timed : Prop where
  stop : Main.Downbeat.stop = fun i => (Premiere.program i).f
  entrance : ti = Hyper.mk Main.Downbeat.stop
  length : Ev i, (Premiere.program i).L = AmbientField.P i

section
wvariable Timed

lemma Timed.finish (i) : (Premiere.program i).f = Main.Downbeat.stop i :=
  congrFun Timed.stop.symm i

lemma Timed.play [ReelClock] [ReelClock.Fixed] (i) :
    R.rest i = Icc (ReelClock.a i) (ReelClock.b i) := by
  rw [R.rest, ReelClock.Fixed.finish, ReelClock.Fixed.entrance, Timed.stop]

wvariable Scenery Cage.Cloud

lemma Timed.day (i) : R.rest i = (daylight i).I := by
  rw [R.rest, ← Timed.finish]
  rfl

end

wvariable Theater Relay.Helm HarmonicTransfer.Guard.Rooms

abbrev placed (t : 𝓡) (x : AsymptoticVector3) :=
  scene.g.sect 0 scene.actual.Y (t, x)

structure Hides (t : 𝓡) (y : AsymptoticVector3) : Prop where
  norm : ‖y‖ ≤ 1
  gap : 1 ≤ t → ‖HarmonicTransfer.Rc‖ / Real.exp (p.S 1170) <
    ‖HarmonicTransfer.Nscl • (y - HarmonicTransfer.Slot.center t)‖
  hidden : ∀ z ∈ Airspace.space t, (stepFee 350)⁻¹ < ‖y - z‖

/-- Through active workspace; through testing windows. -/
class Backstage [Scenery] : Prop where
  hide (t) : t ∈ scene.showtime.span → ∀ x ∈ scene.active, Hides t (placed t x)
  period (i) : R.rest i = (Scenery.f i).period
  mem {T t} : Represents T t → (Ev i, T i ∈ R.rest i) → t ∈ scene.showtime.span

omit [LayerGeneration.Premiere] [Cuts] in
lemma Backstage.within [Scenery] [Backstage] {T t} (h : Cargo.Within Scenery.f T t) :
    (Ev i, T i ∈ R.rest i) ∧ t ∈ scene.showtime.span :=
  let ht := h.2.mono fun i hi => (Backstage.period i).symm ▸ hi
  ⟨ht, Backstage.mem h.1 ht⟩

/-- Beam readings always at clear sites. -/
class Viewport : Prop where
  shell (t : Tm) : t ∈ Age.life → PortObservation.shell ⊆ Airspace.space t.col
  eye (t : Tm) : t ∈ cavity → PortObservation.eye (pole t) ⊆ Airspace.space t.col

section
omit [HarmonicTransfer.Guard.Rooms] [LayerGeneration.Premiere] [Main.Downbeat] [Cuts]
wvariable PressureCalendar.Clears

lemma final_day : scene.g.stop = Age.last.col :=
  PressureCalendar.Clears.finish.trans PressureCalendar.col_last.symm

end

end StableCascade.ProbeEstimates

end

end OAI.MathematicalPhysics.NavierStokes

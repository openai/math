module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ResponseSwitchStatement
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposureLaw
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Press
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Round
import OAI.MathematicalPhysics.NavierStokes.StableCascade.ControllerOperation.Program
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.Entropy.Basic

/-!
# Charging deletion and earning comparison

Paper IV CA.2–4, GC.e.

Our deletion pool really can be fixed before the sign challenge.
Design it by admitting **any** two shelf-certified plays with
mic warrants (for the deleted playback legs) and departure
panoramic certificate. No sensor-aperture certificate needed
at this stage. We use this pool later, as we have such
certificates on our visible plays. It includes slopes
and reset readouts with deletion.
-/

open OAI.Analysis.AsymptoticField.Entropy OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace StableCascade.DeletionComparison

open Analysis.AsymptoticField StableCascade RegularStages CapsuleExposure ClampProbe Deletion
open CascadeTransport
open scoped FastCol DelayedFeedback.FastGL

/-!
## Setting up to listen, and retuning

We put the observation on a visible fixture in CA trial form with three
additive tuner increments per receiver; every actual choice has a ticket
realizing the trial readout. (CA.3–4, GC.e.)
-/

namespace Listen
open Tuner

/-! ## Margin -/
section

wvariable Running AmbientField.Glints FleetLaw Credit
variable {m : Mode} {f : Film}

omit [Running] in
theorem signal (v : Valid m f) (link : f.issue.l.val = f.packet.val)
    (i) : |cget f.micRead.val i - 1| ≤ 0.002 := by
  have mint := ControllerOperation.aboard v.mintMic
    (ControllerOperation.polish v (AmbientField.Glints.velvet v.fog))
  have pass := ControllerOperation.landing FleetLaw.s (ship1_at.mp v.pass).mic mint
  have post : Seat .late .mic (blank _) f.packet.val.2.1 := by
    rw [← link]
    have h := ControllerOperation.landing FleetLaw.i (ship2_at.mp v.issue).mic pass
    exact h
  have land := ControllerOperation.landing FleetLaw.a (ship0_at.mp v.land).mic post
  rw [← Arrow.At.val v.micRead]
  exact (Credit.read v.micRead.ok ⟨by decide, by decide, by decide⟩ land i).1

omit [Running] in
theorem margin [Award] [FarApart] (v : Valid m f) (link : f.issue.l.val = f.packet.val)
    (i) : |cget (balance f.dr f.micRead).val i| ≤ 1/10 := by
  have two {x : 𝓡} (h : |x - 1| ≤ 1) : |x| ≤ 2 := by
    rw [← sub_add_cancel x 1]
    exact (abs_add_le ..).trans ((add_le_add h le_rfl).trans (by norm_num))
  have sr := two ((signal v link i).trans (by norm_num))
  have n : ‖cget f.dr.val i - 1‖ < 1 := (trim_close v i).trans_lt (by trop [])
  have a : |cget f.dr.val i - 1| ≤ 1 := by
    by_contra! e
    have h := norm_mono zero_le_one e.le
    rw [norm_one, norm_abs_eq_norm] at h
    exact n.not_ge h
  change |cget (ControllerOperation.hear _ _ _) i| ≤ _
  rw [ControllerOperation.hear, cget_smul, cget_chad_real, smul_eq_mul, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul (two a) sr (abs_nonneg _) (by norm_num)) (abs_nonneg _)).trans (by norm_num)
end

section

wvariable Width

omit [Params] in
theorem ni_hear : NearlyInternal (fun x : Mic.X × Mic.X => ControllerOperation.hear _ x.1 x.2) :=
  (NearlyInternalOn.const _).smul ni_chad

omit [Params] in
theorem ni_balance : NearlyInternal (fun x : Dot Mic.X × Dot Mic.X => balance x.1 x.2) := by
  have h : NearlyInternal (fun x : Dot Mic.X × Dot Mic.X => x) := NearlyInternalOn.id
  have pair := (ni_hear.after (h.fst.fst.prod h.snd.fst)).prod
    ((ni_hear.after (h.fst.fst.prod h.snd.snd)).add (ni_hear.after (h.fst.snd.prod h.snd.fst)))
  exact pair

wvariable Activation.Screens

public noncomputable abbrev bank (f : Film) : Dot Bank := f.tray.l.l

abbrev heard (f : Film) := balance f.dr f.micRead

wvariable Visible Width.Poly Running Width.Sized FarApart

/-- Trial prescription. `z.1.2` is the second row of the first couple in the zip.
This is the arrival slot, so we are reading on the slot *after* passage across
the aperture. -/
def experiment : ca.Trial (Zip space) :=
  trial (heard (visible.tape 0)).val (bank (visible.tape 0)).val
    (fun z => (heard (visible.tape z.1.2)).vel)
    (fun z => (bank (visible.tape z.1.2)).vel)

omit [Running] [Visible] [Width.Poly] [Width.Sized] [FarApart] in
theorem rich [DeskLaw] {m f} (v : Valid m f) : Rich (bank f).val := by
  change Rich f.tray.val.1.1
  rw [← Arrow.At.val v.tray]
  exact ⟨_, _, _, DeskLaw.valid v.tray.ok⟩
end

/-! ## Coupling actual retuning to trial picks -/
section

wvariable Width.Poly Width.Sized FarApart

theorem tune (w : ControllerOperation.Ticket) (t : Bank) (z : Mic.X) :
    z + ∑ c, ControllerOperation.tune _ c (w.lit t) = z + ∑ c, dial w.tone c t := by
  refine congrArg (z + ·) (Finset.sum_congr rfl (fun c _ => ?_))
  exact (w.tone_lit_represents t c (represents_reprSeq _)).eq
    (dial_represents (represents_reprSeq w.tone) (represents_reprSeq _) c)

end

wvariable VisibleLaw PanelLaw Running Credit Award
  AmbientField.Glints CascadeTransport.FleetLaw DeskLaw
  ResponseSwitch.Stocked

theorem trialLaw : TrialLaw experiment where
  regular := by
    have station := VisibleLaw.station
    have v := station.good.valid 0
    have taps := Running.offers visible.mode
    have nt := station.good.ni_tape taps.tray
    have dr : NearlyInternal (fun r => (visible.tape r).dr) := nt.fst.snd.fst.prod nt.snd.snd.fst
    have mic := station.good.ni_tape taps.micRead
    have nh := ni_balance.after (dr.prod mic)
    change NearlyInternal (fun r => heard (visible.tape r)) at nh
    exact regular _ _ _ _ ResponseSwitch.Stocked.tail (rich v)
      (margin v (station.packetTie.tape station.good 0 0))
      (nh.snd.after NearlyInternalOn.id.fst.snd) (nt.snd.fst.fst.after NearlyInternalOn.id.fst.snd)
  retune u := by
    let w := { Visible.ticket with tone := u }
    refine ⟨w, rfl, rfl, ?_, fun a => ?_⟩
    · rw [experiment, trial_read]
      exact tune w (bank (visible.tape 0)).val _
    · rw [experiment, trial_dotRead]
      exact tune w (bank (visible.frame a.next)).vel _

end Listen

namespace Ledger
open ExchangeMoments ChronologicalExpansion Listen Tuner

/-! ## Compact records -/

section
variable [Scale]
variable {X Y : Type} {X₀ Y₀ : RepresentativeSequence Type} [Model X X₀] [Model Y Y₀]
variable {ι : Type} {d : ℝ}

/-- Records fitting a low-bit pool. -/
def Cheap (d : ℝ) (x : ι → X) : Prop := LowBits d (Set.range x)

variable {x : ι → X} {y : ι → Y}

lemma Cheap.low (h : Cheap d x) : LowBits d (Set.range x) := h

lemma cheap {S} (h : LowBits d S) (mem : ∀ i, x i ∈ S) : Cheap d x :=
  h.subset (Set.range_subset_iff.mpr mem)

lemma Cheap.pair (h : Cheap d x) (k : Cheap d y) :
    Cheap d (fun i => (x i, y i)) :=
  cheap (h.low.prod k.low) (fun _ => ⟨Set.mem_range_self _, Set.mem_range_self _⟩)

lemma Cheap.mapOn (h : Cheap d x) {S : Set X} {f : X → Y}
    (nf : NearlyInternalOn f S) (mem : ∀ i, x i ∈ S) :
    Cheap d (fun i => f (x i)) :=
  cheap (h.low.image (nf.mono (Set.range_subset_iff.mpr mem))) (fun i => ⟨_, ⟨i, rfl⟩, rfl⟩)

lemma Cheap.map (h : Cheap d x) {f : X → Y} (nf : NearlyInternal f) :
    Cheap d (fun i => f (x i)) :=
  h.mapOn nf (fun _ => trivial)

lemma Cheap.fst {z : ι → X × Y} (h : Cheap d z) :
    Cheap d (fun i => (z i).1) :=
  h.map NearlyInternalOn.id.fst

lemma Cheap.snd {z : ι → X × Y} (h : Cheap d z) :
    Cheap d (fun i => (z i).2) :=
  h.map NearlyInternalOn.id.snd

lemma Cheap.congr {x' : ι → X} (h : Cheap d x) (e : ∀ i, x i = x' i) :
    Cheap d x' :=
  (funext e) ▸ h

lemma Cheap.pairD {a : ι → Dot X} {b : ι → Dot Y}
    (h : Cheap d a) (k : Cheap d b) :
    Cheap d (fun i => ⦗a i, b i⦘) :=
  (h.fst.pair k.fst).pair (h.snd.pair k.snd)

lemma Cheap.l {a : ι → Dot (X × Y)} (h : Cheap d a) :
    Cheap d (fun i => (a i).l) :=
  h.fst.fst.pair h.snd.fst

lemma Cheap.r {a : ι → Dot (X × Y)} (h : Cheap d a) :
    Cheap d (fun i => (a i).r) :=
  h.fst.snd.pair h.snd.snd

end

/-! ## Deletion records -/
section

wvariable Width

abbrev BatchY (d) := Dot (Batch d .mic).X
abbrev Chronicled {d} (x : BatchY d) := ∀ j, Journal (dget x j)

wvariable Activation.Screens Express Fleet Locator Gates Width.Poly Width.Sized FarApart

public noncomputable abbrev replay (f g : Film) : Dot ca.Y :=
  balance g.dr (splice f g) + (offset (bank g).val, offset (bank g).vel)

public noncomputable abbrev slant (g : Film) : ca.Y :=
  Tuner.slope (bank g).val (bank g).vel

wvariable Running

/-- Free witness supplying one side of a deletion. -/
public structure Record (f : Film) : Prop where
  valid : ∃ m, Valid m f
  base : (ControllerOperation.minusView f).val ∈ Shelf.minus
  vel : (ControllerOperation.minusView f).vel ∈ Shelf.minus
  journal (j) : Journal (dget f.mintMic j)
  sail : Rostered .sail (silence _ f.air1) .mic
  issue : Rostered .issue (silence _ f.air2) .mic
  arrive : Rostered .arrive f.air0 .mic

abbrev Page := {f : Film // Record f}

def pool : Set ca.Y :=
  Set.range (fun g : Page => slant g.val) ∪
  Set.range (fun x : Page × Page => (replay x.1.val x.2.val).val) ∪
  Set.range (fun x : Page × Page => (replay x.1.val x.2.val).vel)

public class Coverage [DeletePool] : Prop where
  recorded {f g} : Record f → Record g → slant g ∈ deletePool ∧
    (replay f g).val ∈ deletePool ∧ (replay f g).vel ∈ deletePool

end

/-! ## Invoices -/

section

lemma rides : Crew.carries .late .mic := by decide

wvariable Width.Poly Width.Sized FarApart
variable {ι : Type}

structure Ticket {d} (x : ι → BatchY d) : Prop where
  cheap : Cheap ca.d x
  scroll : ∀ i, Chronicled (x i)

wvariable Locator Express Fleet

lemma Ticket.travel [Freight] {l} (r : CascadeTransport.rides l .mic)
    {x : ι → BatchY (embarks l)} (h : Ticket x)
    {a : ι → Dot (Air l).X} (s : ∀ i, Rostered l (a i) .mic) :
    Ticket (fun i => (ride l .mic).run ⦗a i, x i⦘) := by
  choose w b using fun i => s i r
  have bill i j := b i (x i) j (h.scroll i j)
  refine ⟨?_, fun i j => (bill i j).arr⟩
  exact Ledger.cheap
    (Freight.low (Locator.ni (route l) .mic) (by rw [← Real.exp_le_exp]; trop []) h.cheap.low)
    (fun i => ⟨_, Set.mem_range_self i, w i, bill i⟩)

wvariable Running ShelfLaw
omit [Running]

variable {f g : ι → Film}

lemma pv (h : ∀ i, Record (f i)) :
    Cheap ca.d (fun i => ControllerOperation.minusView (f i)) := by
  have low := ShelfLaw.minus_bits.mono (e := ca.d) (by rw [← Real.exp_le_exp]; trop [])
  exact cheap (low.prod low) (fun i => ⟨(h i).base, (h i).vel⟩)

lemma mint [CapsuleExposure.Regular] (h : ∀ i, Record (f i)) :
    Ticket (fun i => (f i).mintMic) := by
  refine ⟨?_, fun i => (h i).journal⟩
  choose m v using fun i => (h i).valid
  have p := pv h
  have low : Cheap ca.d (fun i => (f i).mintIn) := p.l.pairD p.r.r
  have gate := Regular.mint .late .mic (blank _)
  have t := low.mapOn gate.reg.ni_run (fun i => (v i).mintMic.ok)
  exact t.congr (fun i => (v i).mintMic.run)

wvariable CapsuleExposure.Regular

lemma crossing [Freight] [Bid] [Legacy]
    (h : ∀ i, Record (f i)) (k : ∀ i, Record (g i)) :
    Cheap ca.d (fun i => splice (f i) (g i)) := by
  have boat := (mint h).travel (l := .sail) rides (fun i => (h i).sail)
  have box := boat.travel (l := .issue) rides (fun i => (h i).issue)
  have delivered := box.travel (l := .arrive) rides (fun i => (k i).arrive)
  have p := pv k
  have low := p.l.pairD (p.r.l.pairD (p.r.r.l.pairD delivered.cheap))
  refine low.mapOn (Legacy.ni .late .mic) ?_
  intro i
  obtain ⟨_, v⟩ := (k i).valid
  have b := Bid.read.mp v.micRead.ok
  exact ⟨b.1, b.2.1, b.2.2.1⟩

lemma tray (h : ∀ i, Record (f i)) :
    Cheap ca.d (fun i => (f i).tray) := by
  choose m v using fun i => (h i).valid
  have p := pv h
  have t := (p.l.pairD p.r.r.l).mapOn (Regular.tray .late).reg.ni_run
    (fun i => (v i).tray.ok)
  exact t.congr (fun i => (v i).tray.run)

lemma ratio [DeskLaw] (h : ∀ i, Record (f i)) :
    Cheap ca.d (fun i => slant (f i)) := by
  refine (tray h).l.l.mapOn slope_ni (fun i => ?_)
  obtain ⟨_, v⟩ := (h i).valid
  exact Tuner.unit _ (rich v)

lemma record [Freight] [Bid] [Legacy]
    (h : ∀ i, Record (f i)) (k : ∀ i, Record (g i)) :
    Cheap ca.d (fun i => replay (f i) (g i)) := by
  have t := tray k
  have raw := (t.r.l.pair (crossing h k)).map ni_balance
  have d := t.l.l
  have reset := (d.fst.map offset_ni).pair (d.snd.map offset_ni)
  have tot := (raw.pair reset).map (NearlyInternalOn.id.fst.add NearlyInternalOn.id.snd)
  exact tot

lemma low [Freight] [Bid] [Legacy] [DeskLaw] :
    LowBits ca.d pool := by
  have readings := record (fun x : Page × Page => x.1.property) (fun x => x.2.property)
  exact ((ratio (fun x : Page => x.property)).low.union readings.fst.low).union readings.snd.low

end

public theorem reserve [Freight] :
    WStep (Running ShelfLaw CapsuleExposure.Regular Bid Legacy DeskLaw Locator Width.Poly Width.Sized
      FarApart) (DeletePool DeleteLaw : Coverage) := by
  filter_upwards
  intros
  let d : DeletePool := ⟨pool⟩
  refine ⟨d, ⟨low⟩, ⟨?_⟩⟩
  intro f g hf hg
  let x : Page × Page := (⟨_, hf⟩, ⟨_, hg⟩)
  exact ⟨.inl (.inl ⟨x.2, rfl⟩), .inl (.inr ⟨x, rfl⟩), .inr ⟨x, rfl⟩⟩

/-! ## Cashing in the pool -/

section

wvariable VisibleLaw Running

/-- We can take the nominal reset readout at any shot. -/
lemma actual (a : Shot space) :
    let g := visible.frame a.next
    experiment.base = (heard g).val + offset (bank g).val ∧
    experiment.dotBase (trialZip a) = (heard g).vel + offset (bank g).vel ∧
    experiment.slope (trialZip a) = slant g := by
  intro g
  have good := VisibleLaw.platform.good
  have taps := Running.offers visible.mode
  have tray : (visible.tape 0).tray.val = g.tray.val := good.val_tape taps.tray 0 _
  have dial : (bank (visible.tape 0)).val = (bank g).val := congrArg (·.1.1) tray
  have heard_eq : (heard (visible.tape 0)).val = (heard g).val :=
    congrArg₂ (ControllerOperation.hear _) (congrArg (·.2.1) tray) (good.val_tape taps.micRead 0 _)
  rw [experiment, trial_base, trial_dotBase, trial_slope, dial, heard_eq]
  exact ⟨rfl, rfl, rfl⟩

wvariable Coverage Engraved

lemma compared [DeskLaw] (regular : TrialLaw experiment)
    (invoice : ∀ a, Record (visible.frame a))
    (price : ∀ a, ‖(bank (visible.frame a)).vel‖ ≤ Real.exp (1.01 * ca.p)) :
    Comparison where
  trial := by
    refine ⟨experiment, regular, fun a => ?_⟩
    let f := visible.frame a
    let g := visible.frame a.next
    let addend := (offset (bank g).val, offset (bank g).vel)
    have err : ‖heard g + addend - (replay f g + ca.gain • flashback a)‖ ≤
        Real.exp (-ca.t - 80 * ca.p) := by
      rw [replay, add_right_comm _ addend, add_sub_add_right_eq_sub]
      exact Engraved.error a
    obtain ⟨mem, del, dot⟩ := Coverage.recorded (invoice a) (invoice a.next)
    obtain ⟨base, reading, rate⟩ := actual a
    have unit := Tuner.unit _ (rich (VisibleLaw.platform.valid a.next))
    refine ⟨by rwa [rate], ?_, ⟨_, del, ?_⟩, ⟨_, dot, ?_⟩⟩
    · rw [rate]
      exact (slope_le _ unit _).trans (price _)
    · rw [base]
      exact (max_le_iff.mp err).1
    · rw [reading]
      exact (max_le_iff.mp err).2

end

public theorem finish :
    WStep (VisibleLaw Running Coverage Engraved DeskLaw Prints Seasons VisibleShelf
      PaletteLaw SignedShots AssayBounds.Admission Payola Tests.Meter
      PanelLaw Credit Award AmbientField.Glints CascadeTransport.FleetLaw ResponseSwitch.Stocked)
        (: Comparison) := by
  filter_upwards
  intros
  apply compared trialLaw
  · intro a
    have v := VisibleLaw.platform.valid a
    have eras := Seasons.issued v
    exact ⟨⟨_, v⟩, VisibleShelf.val a, VisibleShelf.vel a, Prints.mic v,
      (eras .sail).roster_deleted (.inl (by decide)),
      (eras .issue).roster_deleted (.inl (by decide)),
      (eras .arrive).roster_arrive rfl (by decide)⟩
  · intro a
    have stub := signed_stub chosenSign a
    let x := (visible.frame a).tray.vel
    let y := (chosenRef.frame a).tray.vel
    have close : ‖x - y‖ ≤ _ :=
      (max_le_iff.mp (VisibleLaw.near a (Running.offers _).tray)).2
    have small : ‖x‖ ≤ Real.exp (1.01 * ca.p) :=
      um_pass (close.trans (by trop [])) (stub.tray.trans (by trop []))
    exact (norm_fst_le x.1).trans ((norm_fst_le x).trans small)

end Ledger
end StableCascade.DeletionComparison

end

end OAI.MathematicalPhysics.NavierStokes

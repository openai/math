module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.Engraving
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Deletion.DeletionPlayback
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposure.Gouache
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Invoice
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Season
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Root

/-!
# Pressing the prints

IV §CA.3. Package the signed plays, whose transmission fields
give our insertion data. Analyze both transmitter and
receiver spools; assemble casts from pairs of adjacent shots.
The signed runs, in which direct transmission is switched off,
still have the *fields* for transmission. All this has both a
value and a first variation component.

On the zipped reference set `refSet`, we have exact
spools and pickup data decodable as panel taps. Any showing of
a zip has the same chart; its clock decoded from another tap.
These give a joint family of sessions over the zip range.
Their impressions give the reference experimental arrays.

The Weather module uses the same machinery on visible plays.
-/

open OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.AsymptoticField.ValuationHistory
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace StableCascade.Deletion
open Analysis.AsymptoticField StableCascade ChronologicalExpansion RegularStages CascadeTransport
open CapsuleExposure SensingAperture Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

wvariable Width
open ClampProbe
open scoped DelayedFeedback.FastGL

/-! ## Air follows the (invisible) film -/

section
variable {l : Leg} {y : Dot (Air l).X}

lemma dry_lane {a : Atlas l} (hy : Sunny a y) : y.r.l = 0 := by
  obtain ⟨_, _, _, _, _, h, k, _⟩ := hy
  change (y.val.2.1, y.vel.2.1) = 0
  rw [h, k]
  cases l <;> rfl

wvariable Express Fleet Gimbal FarApart TorqueLaw Locator
variable {k : Crew}

lemma temper (h : Season l y) (hy : Sunny (.late l) y)
    (r : rides l k) : Tempered r y :=
  ⟨h.gate, fun j =>
    h.tame (.inr (dry_lane hy)) r j gauge_pos mild_lt ((dm_le_iff gauge_pos).mpr
      ⟨((TorqueLaw.torque l).bound h.gate _).trans (by trop []),
       ((TorqueLaw.torque l).sharp h.gate hy _).trans (by trop [])⟩)⟩

end

/-! ## Spools of films -/

section
wvariable Activation.Screens

/-- Microphone transfer parameters. -/
def disc (f : Film) : Dot Disc.X :=
  ⦗f.fog, f.enter, f.flash, f.dr⦘

/-- Receiver spool on the departure frame. -/
def rx (f : Film) : Dot (Spool .mic).X :=
  ⦗f.air1, f.air2, f.mintMic⦘

/-- Emitter spool (shared air). -/
def tx (f : Film) : Dot (Spool .sign).X :=
  ⦗f.air1, f.air2, f.exit.r⦘

/-- Receiver data on the next frame. -/
def pickup (f : Film) : Dot Pickup.X :=
  ⦗f.air0, disc f⦘

abbrev sky (f : Film) (b : Bool) := f.outside (hop b)

lemma winds_rx (f) (b) : winds (rx f) b = sky f b := by
  cases b <;> rfl

lemma winds_tx (f) (b) : winds (tx f) b = sky f b := by
  cases b <;> rfl

section
variable {f g : Film}

lemma rx_agrees (h : Agrees f g) : rx f = rx g := by
  rw [rx, rx, h.air1, h.air2, h.mintMic]

lemma pickup_agrees (h : Agrees f g) : pickup f = pickup g := by
  rw [pickup, pickup, disc, disc, Film.dr, Film.dr, h.air0, h.fog, h.enter, h.flash, h.tray]

lemma sky_agrees (h : Agrees f g) (b) : sky f b = sky g b := by
  rw [← winds_rx, ← winds_rx, rx_agrees h]

lemma fuels_agrees [Gimbal] (h : Agrees f g) (j) :
    fuels sign_side (tx f) j = fuels sign_side (tx g) j := by
  funext b
  simp only [fuels, winds_tx, sky_agrees h]

lemma tx_agrees [Gimbal] (h : Agrees f g) {j} (hp : parcel (tx f) j = parcel (tx g) j) :
    ferry sign_side (tx f) j = ferry sign_side (tx g) j := by
  rw [ferry, ferry, hp, fuels_agrees h j]

end

wvariable Running

/-! ## Exposures -/

section
variable (m : Mode)

lemma tap_rx : Offered m (Spool .mic) rx :=
  let p := Running.offers m
  let t := Running.tides m
  without_expected_type
    (p.pose.r.r.l.pair t.r.l.l).pair
      (((p.pose.r.r.r.pair p.main).pair t.r.r.l).pair p.mintMic)

lemma tap_tx : Offered m (Spool .sign) tx :=
  without_expected_type
    (tap_rx m).l.pair ((tap_rx m).r.l.pair (Running.offers m).exit.r)

lemma tap_pickup : Offered m Pickup pickup :=
  let p := Running.offers m
  without_expected_type
    (p.pose.r.l.r.pair (Running.tides m).l).pair
      (p.fog.pair (p.enter.pair (p.flash.pair p.tray.r.l)))

lemma tap_slotting : Offered m FrameRegistration.Slotting Film.slotting :=
  without_expected_type (Running.offers m).pose.l.l.l

end

section
omit [Running]
variable {m : Mode} {f : Film}

lemma disc_safe [Bid] (h : Valid m f) : SafeDisc (disc f) := by
  obtain ⟨h₀, h₁, h₂, _⟩ := Bid.read.mp h.micRead.ok
  exact ⟨h₀, h₁, h₂⟩

lemma trim_close [Award] (h : Valid m f) i :
    ‖(trim (disc f) i).val - 1‖ ≤ Cost.e 0.0109 := by
  have hs := Award.dr h.tray.ok i
  rw [h.tray.val] at hs
  exact hs

lemma tx_pass (h : Valid m f) :
    cargo (tx f) true = f.pass.l.r.r :=
  (ship1_at.mp h.pass).sign.run

end

/-! ## Signed frames -/

wvariable Palette

abbrev signedFrame (s : ca.Sign) (a : Shot space) := (signed s).frame a

section
wvariable SignedShots

lemma signed_valid (s) (a) : Valid (signed s).mode (signedFrame s a) :=
  (SignedShots.platform s).valid a

section
wvariable PaletteLaw
variable (s t : ca.Sign) (a : Shot space)

omit [Running] in
lemma signed_couple :
    Couple s t (signed s) (signed t) ((signed s).strike a) ((signed t).strike a) := by
  -- Compare both prescribed input rows via their common value;
  -- direct defeq on the two projections can be expensive in kernel replay.
  have fst (f : Fixture) : (f.strike a).1 = a.v a.i := rfl
  exact PaletteLaw.couple s t ((fst _).trans (fst _).symm) (SignedShots.live s t a)

omit [Running] in
lemma signed_agrees : Agrees (signedFrame s a) (signedFrame t a) :=
  (signed_couple s t a).agrees

omit [SignedShots] in
lemma signed_vis : (signedFrame s a).vis = 0 := by
  have h := PaletteLaw.painted s
  exact h.good.dark h.switch _

end

wvariable PacketTravel.Direct PacketTravel.Reservation Gimbal

/-- Playback data priced on signed plays. -/
class SignedPlay : Prop where
  sunny (s a b) : Sunny (.late _) (sky (signedFrame s a) b)
  packed (s a) : Packed mic_side (rx (signedFrame s a))
  transmit (s a) : Packed sign_side (tx (signedFrame s a))
  welcome (s a) : Welcoming (pickup (signedFrame s a))

wvariable PaletteLaw AssayBounds.Admission Tests.Meter
variable (s : ca.Sign) (a : Shot space)

section
omit [Gimbal]

lemma signed_porch : AssayBounds.Porch (signedFrame s a) :=
  AssayBounds.porch_tape (PaletteLaw.painted s).good (PaletteLaw.painted s).green
    ((SignedShots.platform s).mega a)

lemma signed_sunny (b) : Sunny (.late _) (sky (signedFrame s a) b) := by
  cases b
  · exact (signed_porch s a).air1
  · exact (signed_porch s a).air2

wvariable Payola

lemma signed_stub : Stub (signedFrame s a) :=
  Payola.stub (signed_valid s a) (signed_vis s a)
    (signed_porch s a).pose (signed_porch s a).land

lemma signed_meter [Bid] [Award] [Legacy] :
    Capped (disc (signedFrame s a)) := by
  have h := signed_stub s a
  have v := signed_valid s a
  refine (disc_safe v).capped h.glint.pos.le (by trop [])
    ⟨h.glint.fog, h.enter, h.flash⟩ ((dm_le_iff gauge_pos).mpr ?_)
  have t := Award.tray v.tray.ok
  rw [v.tray.val] at t
  exact ⟨le_of_max_le_left (le_of_max_le_right t),
    (le_of_max_le_left (le_of_max_le_right h.tray)).trans (by trop [])⟩

end

wvariable TorqueLaw Seasons Prints Payola

lemma signed_packed : Packed mic_side (rx (signedFrame s a)) where
  air b := by
    rw [winds_rx]
    exact temper (Seasons.issued (signed_valid s a) _) (signed_sunny s a b) _
  journal := Prints.mic (signed_valid s a)
  price := (dm_le_iff gauge_pos).mpr
    ⟨(signed_stub s a).mic.trans (by trop []),
      (signed_stub s a).mic_vel.trans (by trop [])⟩

lemma signed_transmit : Packed sign_side (tx (signedFrame s a)) where
  air b := by
    rw [winds_tx]
    exact temper (Seasons.issued (signed_valid s a) _) (signed_sunny s a b) _
  journal := Prints.sign (signed_valid s a) (signed_vis s a)
  price := (dm_le_iff gauge_pos).mpr
    ⟨(signed_stub s a).sign.trans (by trop []),
      (signed_stub s a).sign_vel.trans (by trop [])⟩

lemma signed_play [Bid] [Award] [Legacy] : SignedPlay where
  sunny := signed_sunny
  packed s a := signed_packed s a
  transmit s a := signed_transmit s a
  welcome s a :=
    ⟨temper (Seasons.issued (signed_valid s a) .arrive) (signed_porch s a).air0 _, signed_meter s a⟩

end

end

/-! ## From signed frames to casts -/

section
wvariable Width.Poly Width.Sized FarApart

/-- Emitter index for each column. -/
def seat : Ultra ca.ColIx → Ultra (Idx .sign) :=
  Ultra.map (fun i => (toColumn i).symm)

/-- Aperture caps. -/
lemma caps [MemoryGeometry.Roster] [Layout.Sound] : cues.Caps :=
  Layout.Sound.clustered.toCaps

lemma ni_seat : NearlyInternal seat := Ultra.ni_map _

lemma represents_seat {j j₀} (h : Represents j₀ j) :
    Represents (fun i => (toColumn i).symm (j₀ i)) (seat j) := Ultra.represents_map _ h

lemma post_seat {s j b} (h : Pigment s j b) : post s (seat j) b := by
  have e := Ultra.ev_eq (represents_reprSeq (seat j)) (represents_seat (represents_reprSeq j))
  exact (e.and h).mono fun _ ⟨e, p⟩ => by simpa only [e, Equiv.apply_symm_apply] using p

end

section
wvariable Activation.Screens Palette Gimbal Gates

/-- Record of a cast, one adjacent pair. -/
def take (f g : Film) : Cast ca where
  rx := receive (rx f) (pickup g)
  tx j := ferry sign_side (tx f) (seat j)

wvariable Running

/-- Cast at any signing. -/
def sample (s : ca.Sign) (a : Shot space) :=
  take (signedFrame s a) (signedFrame s a.next)

/-- Two casts for the reference (both constant signings). -/
def twins (a : Shot space) (b : Bool) := sample (flat b) a

wvariable Reference Docking MemoryGeometry.Roster

/-- Ribbon tying reference arrays to signed sessions.
Includes every supplied velocity display for the positive film. -/
class Macrame : Prop where
  impression (a : Shot space) {l} : Display (plusRef.frame a) l →
    Impression reference (refZip a) (ink cues l (twins a))

end

section
wvariable Running Palette Gimbal
omit [Running]

section
wvariable SignedShots PaletteLaw

lemma sample_rx (s a b) : (sample s a).rx = (twins a b).rx :=
  congrArg₂ receive (rx_agrees (signed_agrees s (flat b) a))
    (pickup_agrees (signed_agrees s (flat b) a.next))

lemma sample_tx (s a j b) (h : Pigment s j b) :
    (sample s a).tx j = (twins a b).tx j :=
  tx_agrees (signed_agrees s (flat b) a)
    ((signed_couple s _ a).cell _ (post_seat h) (flat_post b _))

end

wvariable SignedPlay Adapter GimbalLaw Legacy

lemma sample_ok (s a) : (sample s a).OK where
  rx := receivers (fun _ _ => SignedPlay.packed s a) (fun _ _ => SignedPlay.welcome s a.next)
    (.const _) (.const _) .id
  tx := ferries (fun _ _ => SignedPlay.transmit s a) (.const _) ni_seat

wvariable SignedShots PaletteLaw

lemma both (a) : Both (twins a) where
  ok b := sample_ok (flat b) a
  rx := sample_rx (flat true) a false
  fuel j := fuels_agrees (signed_agrees (flat true) (flat false) a) (seat j)

end

/-! ## Pressing the reference sessions -/

section
wvariable Activation.Screens Docking FarApart
variable {l m : Lease} {f : Film}

lemma Display.valid (h : Display f l) : l.Valid := by
  obtain ⟨_, _, hl⟩ := h.ticket
  exact hl.toValid

lemma Display.chart (h : Display f l) : l.X = move Docking.chart := by
  obtain ⟨_, _, hl⟩ := h.ticket
  exact hl.chart

lemma Display.rate (h : Display f l) {t} (ht : t ∈ times) {s : Hyper ℝ}
    (hs : s.ProjectsTo t) :
    l.clock t = f.slotting.vel.2.1 s := by
  rw [← hs.col]
  exact h.clock (hs.mem_colRange ht)

lemma Display.clock_eq (h : Display f l) (g : Display f m) :
    EqOn l.clock m.clock times := by
  intro t ht
  obtain ⟨s, hs⟩ := Hyper.exists_projectsTo t
  rw [h.rate ht hs, g.rate ht hs]

variable {Z : Type} {Z₀ : RepresentativeSequence Type} [Model Z Z₀] {S : Set Z}

/-- Sessions: the slot clock is read straight from the positive spool's
slotting record. This rule holds on every booked display, so transfers
directly through time representatives. -/
lemma displays {F : Z → Film} {L : Z → Lease}
    (hn : NearlyInternalOn (fun z => (F z).slotting) S)
    (h : ∀ z ∈ S, Display (F z) (L z)) : Sessions L S where
  valid z hz := (h z hz).valid
  same z hz w hw := by rw [(h z hz).chart, (h w hw).chart]
  clocks := by
    have w : NearlyInternalOn (fun q : Z × Hyper ℝ => (F q.1).slotting.vel.2.1 q.2) (S ×ˢ univ) :=
      NearlyInternalOn.atCad (hn.snd.snd.fst.comp NearlyInternalOn.id.fst
        (fun _ hp => hp.1)) NearlyInternalOn.id.snd
    obtain ⟨a, ha⟩ := w
    refine ⟨a, fun q₀ q hq hq₀ => ?_⟩
    dsimp only
    rw [(h _ hq.1).rate hq.2 (Hyper.projectsTo_mk.mpr hq₀.2)]
    exact @ha q₀ (q.1, _) ⟨hq.1, trivial⟩ ⟨hq₀.1, rfl⟩

end

wvariable Running Palette

/-! ## Zip range

Decode the frames on the zip set by an inverse to `refZip`. Doesn't
matter which preimage is used.
-/

local instance (S : DelayedFeedback.Setup) : Nonempty (Shot S) := ⟨⟨0, by simp, 0⟩⟩

def unwind := Function.invFun refZip

section
omit [Running]

lemma wound {z} (hz : z ∈ refSet) : refZip (unwind z) = z :=
  Function.invFun_eq hz

lemma ref_mem (a) : refZip a ∈ refSet := ⟨a, rfl⟩

def spoolPair (b : Bool) (a : Shot space) :=
  ((signed (flat b)).strike a, (signed (flat b)).strike a.next)

lemma ni_pair (b) : NearlyInternalOn (spoolPair b ∘ unwind) refSet := by
  cases b
  · exact NearlyInternalOn.id.snd.congr (fun z hz => congrArg Prod.snd (wound hz))
  · exact NearlyInternalOn.id.fst.congr (fun z hz => congrArg Prod.fst (wound hz))

lemma rewind (b a) :
    signedFrame (flat b) (unwind (refZip a)) = signedFrame (flat b) a ∧
    signedFrame (flat b) (unwind (refZip a)).next = signedFrame (flat b) a.next := by
  have h := wound (ref_mem a)
  have e : spoolPair b (unwind (refZip a)) = spoolPair b a := by
    cases b
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  exact ⟨congrArg (signed (flat b)).tape (congrArg Prod.fst e),
    congrArg (signed (flat b)).tape (congrArg Prod.snd e)⟩

end

wvariable Gimbal

omit [Running] in
lemma twins_zip (a) : twins (unwind (refZip a)) = twins a := by
  funext b
  exact congrArg₂ take (rewind b a).1 (rewind b a).2

wvariable SignedPlay Adapter GimbalLaw Legacy
wvariable SignedShots PanelLaw

lemma series (b) : Cast.Series (fun z => twins (unwind z) b) refSet := by
  have k := (SignedShots.platform (flat b)).good
  have r := (k.ni_tape (tap_rx _)).after (ni_pair b).fst
  have p := (k.ni_tape (tap_pickup _)).after (ni_pair b).snd
  have t := (k.ni_tape (tap_tx _)).after (ni_pair b).fst
  refine ⟨receivers (fun q _ => SignedPlay.packed (flat b) (unwind q.1))
    (fun q _ => SignedPlay.welcome (flat b) (unwind q.1).next)
    (r.comp NearlyInternalOn.id.fst (fun _ h => h.1))
    (p.comp NearlyInternalOn.id.fst (fun _ h => h.1)) NearlyInternalOn.id.snd,
    ferries (fun q _ => SignedPlay.transmit (flat b) (unwind q.1))
      (t.comp NearlyInternalOn.id.fst (fun _ h => h.1))
      (ni_seat.after NearlyInternalOn.id.snd), fun z _ w _ => ?_⟩
  exact ⟨same_receive (k.val_tape (tap_rx _) _ _) (k.val_tape (tap_pickup _) _ _)
      (SignedPlay.welcome _ (unwind z).next) (SignedPlay.welcome _ (unwind w).next),
    fun j => same_ferry sign_side (k.val_tape (tap_tx _) _ _) (seat j)⟩

wvariable Exhibitor Layout.Sound

/-- Press the reference, invariant under choice of display for each showing. -/
lemma press : ∃ r : ca.Ref (Zip space), r.Regular refSet ∧
    ∀ a l, Display (plusRef.frame a) l →
      Impression r (refZip a) (ink cues l (twins a)) := by
  choose l hl using fun z => Exhibitor.showings (unwind z)
  have k := (SignedShots.platform (flat true)).good
  have m := displays ((k.ni_tape (tap_slotting _)).after (ni_pair true).fst) (fun z _ => hl z)
  obtain ⟨r, r₀, r₁⟩ := session caps series m
  refine ⟨r, r₀, fun a y hy => ?_⟩
  have h : Display (plusRef.frame a) (l (refZip a)) :=
    Eq.mp (congrArg (fun f => Display f _) (rewind true a).1) (hl _)
  rw [← Cast.ink_congr (h.chart.trans hy.chart.symm) (h.clock_eq hy), ← twins_zip a]
  exact r₁ _ (ref_mem a)

end StableCascade.Deletion

namespace StableCascade.Deletion

open Analysis.AsymptoticField RegularStages CascadeTransport CapsuleExposure PacketTravel
open ChronologicalExpansion ClampProbe SensingAperture

theorem print_reference [Adapter] :
    WStep (Running PaletteLaw SignedShots Exhibitor AssayBounds.Admission Tests.Meter
      Seasons GimbalLaw TorqueLaw Prints Payola Bid Award Legacy Layout.Sound
      PanelLaw) (SignedPlay Reference RefLaw : Macrame) := by
  apply Filter.Eventually.of_forall
  intros
  have := signed_play
  obtain ⟨r, hr, h⟩ := press
  let book : Reference := ⟨r⟩
  exact ⟨this, book, ⟨hr⟩, ⟨fun a {l} => h a l⟩⟩

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes

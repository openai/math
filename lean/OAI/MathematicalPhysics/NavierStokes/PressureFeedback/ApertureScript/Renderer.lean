module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.ScoreWidth
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.LeadingFrame.TiltedLayerRegistration
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.ChamberCriterion
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.NonlinearStack.StaticDataCompatibility
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.AsymptoticField.DirectionalJets

/-!
# Presenting a tilted-island score as a chamber of apertures

Paper III §§RP, RQ. The static construction after gates are assembled.

* `Renderer`: the data from a tilt rig (frames, pitch, shore, rate convention);
  angular spelling and clearance signal; axis choice for duality.
* `Renderer.deck`: generate all the booths, with their playback and wards.
* `Renderer.Price`: required widths, static carrier-pitch check at **joint**
  frame and angular modes, cheap skew, signal contrast.
* `Renderer.Price.ticket`: admissible chamber.
* `Renderer.Price.grip`: compliant registration for the tilted-layer
  geometry on those slots.
* `Script.Plays`: interface with billing.

Upgrading a score to actual playback without assuming an independence
condition on aperture activity: the through-angle-buffer
checks of the manuscript matter here. The probe tag even at mask
buffers identifies one specific slope and requires clock activation
with **exact** rate; earlier clearances have already occupied. Across
a pair, tag stability is needed only a bit further inside.

-/

open OAI.Analysis.AsymptoticField.GaugeSpace OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript

open Analysis.AsymptoticField Set
open scoped FastCol

variable [Scale]

open NonlinearStack LeadingFrame
open Material
open Real (exp)
open scoped Matrix Matrix.Norms.Elementwise

variable {n J : ℕ} {I : Type} [Fintype I] [DecidableEq I]

namespace Script

variable (c : Script n) (a : Angles I n)

/-- Slots for billing with this script. -/
structure Plays {W : World I}
    (B : Banner I J) (u : Isle W J) (clock probe : Slot J) : Prop where
  slot : B.slot a.probeTick = probe
  weak : (u.jar probe).reed.weak = true
  wave : u.amp probe = fun z => c.song a z.1 z.2
  strong : u.amp clock = fun z => c.train a z.1 z.2
  sings : ∃ w price, c.Budget a B w price

lemma Plays.legal {c : Script n} {a : Angles I n}
    {W : World I} {B : Banner I J} {u : Isle W J} {clock probe : Slot J}
    (p : c.Plays a B u clock probe) : c.Legal :=
  p.sings.choose_spec.choose_spec.legal

end Script

variable [Params]

/-- Data for an island. `fee` for clock magnitudes; `P`, `s` through-width
and spare width ratio; `M` prices pitches, signals **and** launch separately. -/
structure Renderer (I : Type) (n J : ℕ) where
  rig : RegistrationParameters n
  a : Angles I n
  slot : Cue → Slot J
  spin : Banner.Z I → AsymptoticVector3
  H : Cue → AsymptoticVector3 → AsymptoticVector3
  fee : ℝ
  P : Set AsymptoticVector3
  s : 𝓡
  M : ℝ

namespace Renderer

variable (d : Renderer I n J)

abbrev c := d.rig.score
abbrev Uses := d.c.Use
abbrev wick := d.c.wick d.a
abbrev veil := d.c.curtain d.a
abbrev heard := d.c.heard d.a

def pins : Script.Reset I :=
  (fun z => clapper z.1 (d.spin z), fun z => clinker z.1 (d.spin z))

def skew (q : Cue) (z : Banner.Z I) :=
  if d.c.rinse then RegistrationParameters.wedge d.spin q z else 0

def start : Node J :=
  (d.slot (if d.c.rinse then .one else .clock)).castSucc

def finish : Node J := (d.slot .probe).succ

def label (i : Slot J) : Cue :=
  if i = d.slot .probe then .probe
  else if i = d.slot .clock then .clock
  else if i = d.slot .two then .two
  else .one

variable (B : Banner I J)

/-! ### Making the booths

Use the Wick's mode field to compute the actual pitch; cut off with a wide veil
to control norms even outside the mask/buffer. For horizontal duality
we only require a label-dependent vector close to pairing to one on
all the intended pitches in this cue; division adjusts along this axis
to get an exact dual on the mask. Because even wide-veiled modes are tagged
and the mode still gives the intended wavevector, we can regularize
the denominator with a cutoff. In fact:

* 2: lit test; 3: mask for duality; 5: buffer; 7: record hearings; 8: pitch veil.
* If the mask is nonzero, an occupant is heard, the pitch veil is full,
  and `k` is an intended pitch: denominator has norm-one.
* Even if we only know the pitch veil nonzero, we have an occupant here;
  the wavevector is an intended pitch. Thus `k` bounded.

See `Price.k_bound`, `den_norm`, `dual` etc.
-/

def k (q : Cue) (z : Banner.Z I) :=
  d.veil q 8 z • LayerMatching.pitch B (d.slot q) ((d.wick q).mode z) z.1

def den (q : Cue) (z : Banner.Z I) :=
  1 + d.veil q 3 z * (d.k B q z ⬝ᵥ d.H q z.1 - 1)

def r (q : Cue) (z : Banner.Z I) := (d.den B q z)⁻¹ • d.H q z.1

def entry (q : Cue) : Booth I where
  tick := d.a.tick q
  reed := ⟨d.c.voice d.a d.pins q, decide (q = .probe)⟩
  k := d.k B q
  r := d.r B q
  mask := d.veil q 3
  buffer := d.veil q 5
  small := d.skew q

def rack (i : Slot J) := d.entry B (d.label i)

def deck {W : World I} (base : DifferentialLayer.Defo W.Sym) : Chamber W J where
  start := d.start
  shore := d.rig.shore
  base := base
  booth := d.rack B

/-- Index the deck by cues (even unused ones); `entry` on used cues. -/
abbrev bo := d.rack B ∘ d.slot

/-! ## Checks -/

structure Axis (f : AsymptoticVector3 → AsymptoticVector3) (M : ℝ) : Prop where
  reg : RegularOn f B.W
  jet : ∀ x ∈ B.W, JetBound B.xdirs f x M
  horizontal : ∀ x ∈ B.W, f x 2 = 0

/-- Exact pitch, and horizontal test vector pairing to 1 mod small. -/
structure Spot (k k' H : AsymptoticVector3) (M : ℝ) : Prop where
  pitch : k = k'
  pairing : ‖k' ⬝ᵥ H - 1‖ < 1
  bound : ‖k'‖ ≤ M

/-- Where a tag may ring. -/
def Zone (x : AsymptoticVector3) : Tag n → Prop
  | .one | .two => True
  | .clock i | .probe i .. => x ∈ d.rig.zone i

structure Order : Prop where
  early : d.c.rinse →
    (d.slot .one).val + 1 = (d.slot .two).val ∧
    (d.slot .two).val + 1 = (d.slot .clock).val
  late : (d.slot .clock).val + 1 = (d.slot .probe).val

/-- Rate bookkeeping common to both P folios and to Q. -/
structure Margin (e : ℝ) (src : Source) (gain factor s : 𝓡) (fee weak M : ℝ) : Prop where
  normalize : gain * factor = 1
  one : 1 ≤ M
  probe : weak ≤ src.probePrice ∧ weak ≤ M
  loud : ‖factor‖ * fee ≤ M
  contrast : fee * ‖s‖⁻¹ ≤ src.contrast
  chirp : M * M ≤ exp e

structure Tuning (h v : ℝ) : Prop where
  buttons : Script.Buttons d.a B d.pins d.fee
  bound : ∀ z ∈ B.S, ‖d.pins.1 z‖ ≤ price 330.2 ∧ ‖d.pins.2 z‖ ≤ price 330.2
  pair : ∀ z ∈ B.S, ∀ z' ∈ B.S, ‖B.cap (z' - z)‖ < 1 → ‖z'.1 2 - z.1 2‖ < v →
    ‖d.pins.1 z' - d.pins.1 z‖ ≤ d.fee * ‖d.s‖⁻¹ ∧
    ‖d.pins.2 z' - d.pins.2 z‖ ≤ d.fee * ‖d.s‖⁻¹
  skew (i j) : B.Ratchet (d.slot .one) (fun z => tinySkew z.1 (d.spin z) i j)
  small : ∀ z ∈ B.S, ‖tinySkew z.1 (d.spin z)‖ ≤ exp (-10 * h)
  block : ∀ z ∈ B.S, ∀ i j, i ≠ 2 → j ≠ 2 → tinySkew z.1 (d.spin z) i j = 0

variable [Farm]

structure Price (e h v : ℝ) : Prop where
  stand : Stand B d.c d.a d.rig.shore d.P d.s d.fee
  order : d.Order
  slot (q) : B.slot (d.a.tick q) = d.slot q
  usage (q) : d.Uses q → (d.wick q).Uses B (d.slot q)
  ok : B.OK
  core : d.rig.shore ⊆ B.core
  zone (i) : Confined (d.rig.zone i) (d.c.lane i).room
  tuning : d.c.rinse → d.Tuning B h v
  margin : Margin e d.rig.source d.rig.gain d.c.factor d.s d.fee d.c.probePrice d.M
  da (q) : d.Uses q → ‖B.da (d.a.tick q)‖ ≤ exp e
  axis (q) : d.Uses q → Axis B (d.H q) d.M
  spot (t) : d.c.OKTag t → ∀ x ∈ B.W, d.Zone x t →
    Spot (LayerMatching.pitch B (d.slot t.cue) (d.a.mode t) x) (d.rig.freq t x) (d.H t.cue x) d.M

end Renderer

namespace Renderer

variable {d : Renderer I n J} {B : Banner I J} {q : Cue}

namespace Order
omit [Fintype I] [DecidableEq I] [Params]

lemma cover (h : d.Order) (i : Slot J)
    (ha : d.start ≤ i.castSucc) (hb : i.succ ≤ d.finish) :
    ∃ q, d.Uses q ∧ d.slot q = i := by
  have h₂ : i.val ≤ (d.slot .probe).val := Nat.le_of_succ_le_succ hb
  have h₁ := h.late
  unfold start at ha
  split at ha
  · rename_i hr
    change (d.slot .one).val ≤ i.val at ha
    have he := h.early hr
    rcases (show d.slot .one = i ∨ d.slot .two = i ∨
        d.slot .clock = i ∨ d.slot .probe = i by
      simp only [Fin.ext_iff]; omega) with rfl | rfl | rfl | rfl
    exact ⟨.one, hr, rfl⟩
    exact ⟨.two, hr, rfl⟩
    exact ⟨.clock, trivial, rfl⟩
    exact ⟨.probe, trivial, rfl⟩
  · change (d.slot .clock).val ≤ i.val at ha
    rcases (show d.slot .clock = i ∨ d.slot .probe = i by
      simp only [Fin.ext_iff]; omega) with rfl | rfl
    exact ⟨.clock, trivial, rfl⟩
    exact ⟨.probe, trivial, rfl⟩

lemma decode (h : d.Order) (hq : d.Uses q) : d.label (d.slot q) = q := by
  have h₁ := h.late
  cases q
  · have := h.early hq
    simp only [label, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · have := h.early hq
    simp only [label, Fin.ext_iff]
    split_ifs <;> first | rfl | omega
  · simp [label, Fin.ext_iff, show (d.slot .clock).val ≠ (d.slot .probe).val by omega]
  · simp [label]

end Order

section
omit [Params]

lemma Order.rack (h : d.Order) (hq : d.Uses q) :
    d.rack B (d.slot q) = d.entry B q :=
  congrArg _ (h.decode hq)

lemma Order.bo (h : d.Order) (hq : d.Uses q) : d.bo B q = d.entry B q :=
  h.rack hq

/-! ## Ratchets -/

variable {i : Slot J}

private lemma label_ratchet {f : AsymptoticVector3 → 𝓡} (h : B.Nice (fun z => f z.1)) :
    B.Ratchet i (fun z => f z.1) where
  toNice := h
  gated _ _ _ _ _ := rfl
  early _ _ _ _ _ := rfl

private lemma ratchet_sum {L : Type} {f : L → Knurl I} (h : ∀ j, B.Ratchet i (f j))
    (s : Finset L) :
    B.Ratchet i (fun z => ∑ j ∈ s, f j z) := by
  simp only [← Finset.sum_apply]
  exact Finset.sum_induction _ (B.Ratchet i) (fun _ _ => Banner.Ratchet.add) (.const 0) fun _ _ => h _

private lemma ratchet_inv {f : Knurl I} (hb : B.OK) (h : B.Ratchet i f)
    (he : ∀ z ∈ B.S, ‖f z‖ = 1) :
    B.Ratchet i (fun z => (f z)⁻¹) := by
  have hne : ∀ z ∈ B.S, f z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (by rw [he z hz]; exact zero_lt_one)
  exact
    { reg := h.reg.inv hne
      loops := fun j z hz => congrArg Inv.inv (h.loops j z hz)
      jet := ⟨_, fun z hz =>
        (h.toNice.cjet hb (fun z hz => (he z hz).le) hz).inv (hne z hz) (he z hz).ge⟩
      gated := fun z hz j a g => congrArg Inv.inv (h.gated z hz j a g)
      early := fun z hz θ θ' e => congrArg Inv.inv (h.early z hz θ θ' e) }

end

variable [Farm]

namespace Price

variable {e h v : ℝ} (P : d.Price B e h v)
include P

lemma budget : d.c.Budget d.a B d.pins d.fee :=
  P.stand.budget P.ok P.core
    (fun q hq => by rw [P.slot]; exact P.usage q hq)
    (fun hr => (P.tuning hr).buttons)

variable {z : Banner.Z I} {t : Tag n}

lemma wick (hq : d.Uses q) : (d.wick q).SetUp B (d.slot q) := by
  rw [← P.slot]
  exact P.budget.wick hq

lemma veil (hq : d.Uses q) {m} (hm : m ≤ 15) :
    B.Ratchet (d.slot q) (d.veil q m) := by
  rw [← P.slot]
  exact P.budget.curtain_ratchet hq hm

lemma k_field (hq : d.Uses q) (j) : B.Ratchet (d.slot q) (d.k B q · j) := by
  simp only [k, LayerMatching.pitch, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  refine (P.veil hq (by decide)).mul ((Banner.Ratchet.const _).mul
    (ratchet_sum (fun i => ?_) Finset.univ))
  have hm := P.budget.mode_ratchet hq i
  rw [P.slot] at hm
  exact hm.mul (label_ratchet (f := fun x => B.grad i x j) (P.ok.grad_nice i j))

/-! ## Ward -/

section

variable (hz : z ∈ B.S)
include hz

lemma ward : d.c.Ward d.a d.pins d.fee z := P.budget.ward hz

lemma track (hq : d.Uses q) : d.c.Track d.a d.pins d.fee z q :=
  (P.ward hz).track hq

lemma hear {m} (hm : m < 7) (ht : d.c.OKTag t) (ha : d.c.atom d.a t m z ≠ 0) :
    d.heard z t :=
  ⟨ht, (((P.ward hz).fold ht).higher hm (by decide) ha).trans_ne one_ne_zero⟩

lemma listen {m} (hm : m < 7) (hq : d.Uses q) (ha : d.veil q m z ≠ 0) :
    ∃ t, t.cue = q ∧ d.heard z t := by
  obtain ⟨t, ht, e, hn⟩ := (P.track hz hq).occupant (by omega : m ≤ 15) ha
  exact ⟨t, e, P.hear hz hm ht hn⟩

lemma eight (ha : d.heard z t) : d.c.atom d.a t 8 z = 1 :=
  ((P.ward hz).fold ha.1).higher (by decide) (by decide) ha.2

lemma outer (ha : d.heard z t) : d.c.atom d.a t 15 z ≠ 0 :=
  (((P.ward hz).fold ha.1).higher (by decide) le_rfl ha.2).trans_ne one_ne_zero

lemma sees (ha : d.heard z t) (m) (hm : m ≤ 15) :
    d.veil t.cue m z = d.c.atom d.a t m z :=
  (P.ward hz).select ha.1 (P.outer hz ha) m hm

lemma hears (ha : d.heard z t) : d.veil t.cue 8 z = 1 :=
  (P.sees hz ha _ (by decide)).trans (P.eight hz ha)

lemma location (ht : d.c.OKTag t) (ha : d.c.atom d.a t 8 z ≠ 0) :
    z.1 ∈ d.rig.shore ∧ d.Zone z.1 t := by
  have hc := P.stand.scenery
  have hw := P.ward hz
  cases t with
  | one =>
    exact ⟨hc.shore_room ht _ ((hw.one ht ha).trans_ne one_ne_zero), trivial⟩
  | two =>
    exact ⟨hc.lit (q := .one) ht (hw.two ht ha).active, trivial⟩
  | clock i =>
    have hr := (hw.clock ha).room.trans_ne one_ne_zero
    exact ⟨hc.shore_lane i _ hr, P.zone i _ hr⟩
  | probe i b j =>
    have hr := (hw.probe ht ha).clock.room.trans_ne one_ne_zero
    exact ⟨hc.shore_lane i _ hr, P.zone i _ hr⟩

lemma keynote_spot (ht : d.c.OKTag t) (ha : d.c.atom d.a t 8 z ≠ 0) :
    Spot (LayerMatching.pitch B (d.slot t.cue) ((d.wick t.cue).mode z) z.1)
      (d.rig.freq t z.1) (d.H t.cue z.1) d.M := by
  have hm : (d.wick t.cue).mode z = _ := (P.ward hz).mode ht ha
  rw [hm]
  exact P.spot _ ht _ hz.1 (P.location hz ht ha).2

lemma k_spot (ha : d.heard z t) :
    Spot (d.k B t.cue z) (d.rig.freq t z.1) (d.H t.cue z.1) d.M := by
  rw [k, P.hears hz ha, one_smul]
  exact P.keynote_spot hz ha.1 ((P.eight hz ha).trans_ne one_ne_zero)

lemma k_bound (hq : d.Uses q) : ‖d.k B q z‖ ≤ d.M := by
  rw [k]
  by_cases h₁ : d.veil q 8 z = 0
  · rw [h₁, zero_smul, norm_zero]
    exact zero_le_one.trans P.margin.one
  obtain ⟨t, ht, rfl, hn⟩ := (P.track hz hq).occupant (by decide) h₁
  have hs := P.keynote_spot hz ht hn
  rw [hs.pitch]
  exact (norm_smul_le ..).trans
    ((mul_le_mul ((P.track hz hq).bound (by decide)) hs.bound (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))

lemma den_norm (hq : d.Uses q) : ‖d.den B q z‖ = 1 := by
  rw [den]
  by_cases h₁ : d.veil q 3 z = 0
  · rw [h₁, zero_mul, add_zero, norm_one]
  obtain ⟨t, rfl, ha⟩ := P.listen hz (by decide) hq h₁
  have hs := P.k_spot hz ha
  have hb : ‖d.veil t.cue 3 z‖ ≤ 1 := (P.track hz hq).bound (by decide)
  rw [hs.pitch]
  trop [hs.pairing, hb]

lemma k_nz (hq : d.Uses q) (hbuf : d.veil q 5 z = 1) : d.k B q z ≠ 0 := by
  obtain ⟨t, rfl, ha⟩ := P.listen hz (by decide) hq (hbuf.trans_ne one_ne_zero)
  have hs := P.k_spot hz ha
  intro h0
  have hp := hs.pairing
  rw [← hs.pitch, h0, zero_dotProduct, zero_sub, norm_neg, norm_one] at hp
  exact lt_irrefl _ hp

lemma dual (hq : d.Uses q) (hm : d.veil q 3 z = 1) :
    d.k B q z ⬝ᵥ d.r B q z = 1 := by
  have hd : d.den B q z = d.k B q z ⬝ᵥ d.H q z.1 := by
    rw [den, hm, one_mul, add_sub_cancel]
  rw [r, dotProduct_smul, smul_eq_mul, ← hd]
  exact inv_mul_cancel₀ (norm_pos_iff.mp ((P.den_norm hz hq).symm ▸ zero_lt_one))

lemma loud (hq : d.Uses q) :
    ‖(d.entry B q).reed.v z‖ ≤ d.M ∧ ‖(d.entry B q).dv z‖ ≤ d.M := by
  by_cases hw : q = .probe
  · subst q
    obtain ⟨ha, hb⟩ := (P.ward hz).weak
    exact ⟨hb.trans P.margin.probe.2, ha.trans P.margin.probe.2⟩
  obtain ⟨he, ha, hb⟩ := (P.track hz hq).strong hw
  refine ⟨hb.trans P.margin.loud, show ‖d.c.dv _ _ _ _‖ ≤ _ from ?_⟩
  rw [he, norm_mul]
  exact (mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans P.margin.loud

end

lemma r_field (hq : d.Uses q) (j) : B.Ratchet (d.slot q) (d.r B q · j) := by
  have hf := P.axis q hq
  have ha (i) : B.Ratchet (d.slot q) (fun z => d.H q z.1 i) :=
    label_ratchet (Banner.nice_label (hf.reg.apply i) ⟨_, fun x hx => (hf.jet x hx).apply i⟩)
  refine (ratchet_inv P.ok ?_ (fun _ hz => P.den_norm hz hq)).mul (ha j)
  exact .add (.const _) ((P.veil hq (by decide)).mul
    ((ratchet_sum (fun i => (P.k_field hq i).mul (ha i)) Finset.univ).add (.const (-1))))

lemma skew_fee (hq : d.Uses q) :
    (∀ i j, B.Ratchet (d.slot q) (fun z => d.skew q z i j)) ∧
    ∀ z ∈ B.S, ‖d.skew q z‖ ≤ exp (-10 * h) ∧
      ∀ i j, i ≠ 2 → j ≠ 2 → d.skew q z i j = 0 := by
  by_cases he : q = .one
  · subst q
    have hr : d.c.rinse := hq
    simp only [skew, hr, RegistrationParameters.wedge, ↓reduceIte]
    exact ⟨(P.tuning hr).skew, fun _ hz =>
      ⟨(P.tuning hr).small _ hz, (P.tuning hr).block _ hz⟩⟩
  · simp only [skew, RegistrationParameters.wedge, ite_eq_right he, ite_self, norm_zero]
    exact ⟨fun _ _ => .const 0, fun _ _ => ⟨(Real.exp_pos _).le, fun _ _ _ _ => rfl⟩⟩

lemma booth_price (hq : d.Uses q) : (d.entry B q).Price B e e h where
  da := by
    change ‖B.da (d.a.tick q)‖ ≤ _
    exact P.da q hq
  k hz := by
    exact (P.k_bound hz hq).trans (by trop [P.margin.one, P.margin.chirp])
  r {z} hz := by
    change ‖d.r B q z‖ ≤ _
    rw [r, norm_smul, norm_inv, P.den_norm hz hq, inv_one, one_mul]
    exact ((P.axis q hq).jet _ hz.1).norm.trans (by trop [P.margin.one, P.margin.chirp])
  horizontal hz := by simp [entry, r, (P.axis q hq).horizontal _ hz.1]
  loud hz := (P.loud hz hq).1.trans (by trop [P.margin.one, P.margin.chirp])
  chirp hz := (mul_le_mul (P.k_bound hz hq) (P.loud hz hq).2
    (norm_nonneg _) (zero_le_one.trans P.margin.one)).trans P.margin.chirp
  small hz := ((P.skew_fee hq).2 _ hz).1
  block hz := ((P.skew_fee hq).2 _ hz).2 _ _

lemma active (hz : z ∈ B.S) (hq : d.Uses q) :
    B.Active (d.slot q) z ↔ (d.wick q).lit z := (P.wick hq).active hz

lemma mask (hz : z ∈ B.S) (hq : d.Uses q) (ha : B.Active (d.slot q) z) {m}
    (lo : 2 < m) (hi : m ≤ 15) : d.veil q m z = 1 := by
  have hl : ‖d.veil q 2 z‖ = 1 := (P.active hz hq).mp ha
  exact (P.track hz hq).fold.higher lo hi
    (norm_pos_iff.mp (hl.symm ▸ zero_lt_one))

lemma valid (hq : d.Uses q) : (d.entry B q).Valid B (d.slot q) where
  slot := P.slot q
  voice := by rw [← P.slot]; exact P.budget.voices hq
  k := P.k_field hq
  r := P.r_field hq
  small := (P.skew_fee hq).1
  mask := P.veil hq (by decide)
  buffer := (P.veil hq (by decide)).toNice
  light hz := (P.track hz hq).bound (by decide)
  onMask hz := (P.track hz hq).fold.higher (by decide) (by decide)
  onBuffer hz := P.k_nz hz hq
  shield hz ha := P.mask hz hq ha (by decide) (by decide)
  dual hz ha := P.dual hz hq (P.mask hz hq ha (by decide) (by decide))
  mode {z} hz ha := by
    have hw := P.wick hq
    have hl := (P.active hz hq).mp ha
    refine ⟨_, hw.slot _ hz hl, hw.one _ hz hl,
      fun _ hh hd => hw.uses.mem.mpr ⟨hh, fun _ => hd⟩, ?_⟩
    change LayerMatching.pitch B _ _ _ = d.k B q z
    rw [k, P.mask hz hq ha (by decide) (by decide), one_smul]

theorem ticket {W : World I} (base : DifferentialLayer.Defo W.Sym) :
    (d.deck B base).Ticket B e h d.finish := by
  unfold deck
  constructor <;> simp only
  · intro i a b
    obtain ⟨q, hq, rfl⟩ := P.order.cover i a b
    rw [P.order.rack hq]
    exact P.valid hq
  · intro i a b
    obtain ⟨q, hq, rfl⟩ := P.order.cover i a b
    rw [P.order.rack hq]
    exact P.booth_price hq
  · intro i a b z hz ha
    obtain ⟨q, hq, rfl⟩ := P.order.cover i a b
    exact P.stand.scenery.lit hq ((P.active hz hq).mp ha)
  · intro i a b
    obtain ⟨q, hq, rfl⟩ := P.order.cover i a b.le
    rw [P.order.rack hq]
    have hw : q ≠ .probe := fun h => by subst q; exact lt_irrefl _ b
    exact decide_eq_false hw

theorem plays {W : World I} (base : DifferentialLayer.Defo W.Sym) :
    d.c.Plays d.a B (d.deck B base).isle (d.slot .clock) (d.slot .probe) where
  slot := P.slot .probe
  weak := by
    change (d.rack B (d.slot .probe)).reed.weak = true
    rw [P.order.rack (q := .probe) trivial]; rfl
  wave := by
    change (d.rack B (d.slot .probe)).reed.v = _
    rw [P.order.rack (q := .probe) trivial]; rfl
  strong := by
    change (d.rack B (d.slot .clock)).reed.v = _
    rw [P.order.rack (q := .clock) trivial]; rfl
  sings := ⟨_, _, P.budget⟩

/-! ## Rig registration -/

section
variable (hz : z ∈ B.S)
include hz

lemma air (hq : d.Uses q) : RegistrationParameters.onAir B (d.bo B) q z ↔ (d.wick q).lit z := by
  rw [RegistrationParameters.onAir, P.order.bo hq]
  change B.Active (B.slot (d.a.tick q)) z ↔ _
  rw [P.slot]
  exact P.active hz hq

lemma signal (hq : d.Uses q) (hn : q ≠ .probe) :
    d.rig.signal (d.bo B) q z = d.c.gain d.a d.pins q z := by
  rw [RegistrationParameters.signal, P.order.bo hq]
  change d.rig.gain * d.c.dv d.a d.pins q z = _
  rw [((P.track hz hq).strong hn).1, ← mul_assoc, P.margin.normalize, one_mul]

lemma first (hr : d.c.rinse) (hf : d.c.First d.a d.pins z) :
    d.rig.First B (d.bo B) d.spin z :=
  ⟨(P.air hz (q := .one) hr).mpr hf.active,
    (P.signal hz (q := .one) hr (by decide)).trans hf.target⟩

lemma both (hr : d.c.rinse) (hf : d.c.Both d.a d.pins z) :
    d.rig.Both B (d.bo B) d.spin z :=
  ⟨P.first hz hr hf.first, (P.air hz (q := .two) hr).mpr hf.active,
    (P.signal hz (q := .two) hr (by decide)).trans hf.target⟩

lemma both_zero (hr : d.c.rinse) (hm : d.c.room 0 z.1 ≠ 0) (he : z.2 = 0) :
    d.rig.Both B (d.bo B) d.spin z :=
  P.both hz hr ((P.ward hz).open_plateau hr hm (by rw [he]; rfl) (by rw [he]; rfl))

lemma clearance (hr : d.c.rinse) :
    ‖d.rig.signal (d.bo B) .one z‖ ≤ price 330.2 ∧
    ‖d.rig.signal (d.bo B) .two z‖ ≤ price 330.2 := by
  rw [P.signal hz (q := .one) hr (by decide),
    P.signal hz (q := .two) hr (by decide)]
  obtain ⟨h₁, h₂⟩ := (P.ward hz).envelope hr
  obtain ⟨h₃, h₄⟩ := (P.tuning hr).bound _ hz
  exact ⟨(norm_le_norm_of_abs_le_abs h₁).trans h₃, (norm_le_norm_of_abs_le_abs h₂).trans h₄⟩

lemma here : d.rig.Here B (d.bo B) d.spin d.heard z where
  hears q hq hb := by
    rw [P.order.bo hq] at hb
    exact P.listen hz (m := 5) (by decide) hq (hb.trans_ne one_ne_zero)
  unique ha hb he := (P.ward hz).unique ha.1 hb.1 he (P.outer hz ha) (P.outer hz hb)
  used ha := ha.1.use
  k ha := by rw [P.order.bo ha.1.use]; exact (P.k_spot hz ha).pitch
  shore ha := (P.location hz ha.1 ((P.eight hz ha).trans_ne one_ne_zero)).1
  skew q hq := by
    rw [P.order.bo hq]
    change d.skew q z = _
    rw [skew]
    split
    · rfl
    · rename_i hr
      exact (ite_eq_right (show q ≠ .one from fun e => by subst q; exact hr hq)).symm
  quiet q hq ha := by
    rw [P.order.bo hq]
    exact ((P.track hz hq).silent ((P.air hz hq).not.mp ha)).2
  clearance := P.clearance hz
  two ha := P.first hz ha.1
    ((P.ward hz).two ha.1 ((P.eight hz ha).trans_ne one_ne_zero))
  clock ha := by
    rw [P.signal hz (q := .clock) trivial (by decide)]
    have hn := (P.eight hz ha).trans_ne one_ne_zero
    have hc := (P.ward hz).clock hn
    exact ⟨(P.location hz ha.1 hn).2, fun hr => P.both hz hr (hc.clearance hr), hc.envelope⟩
  probe ha :=
    let g := (P.ward hz).probe ha.1 ((P.eight hz ha).trans_ne one_ne_zero)
    ⟨ha.1.1, ha.1.2, g.slope, (P.air hz (q := .clock) trivial).mpr g.active,
      P.hear hz (by decide) trivial (g.plateau.trans_ne one_ne_zero),
      (P.signal hz (q := .clock) trivial (by decide)).trans g.target⟩
  price := by
    rw [P.order.bo (q := .probe) trivial]
    exact (P.ward hz).weak.1.trans P.margin.probe.1

end

theorem grip : d.rig.Grip B (d.bo B) d.spin d.heard v where
  here hz := P.here hz
  expand {z z'} hz hz' hd t ha := by
    rw [P.order.bo ha.1.use]
    have hn : ‖B.cap (z - z')‖ < 1 := by
      rw [← neg_sub z' z, B.cap_linear.map_neg, norm_neg]
      exact hd
    change d.veil _ 3 z ≠ 0 → _
    rw [P.sees hz ha 3 (by decide)]
    intro hb
    have hj := (P.budget.pair hz hz').narrow hn ha.1 (by decide) hb
    exact P.hear hz' (by decide) ha.1 (hj.trans_ne one_ne_zero)
  pair hz hz' hd hv q hq hn := by
    rw [P.signal hz hq hn, P.signal hz' hq hn]
    exact (P.stand.variation hz hd P.budget hz'
      (fun hr => (P.tuning hr).pair _ hz _ hz' hd hv) hq).trans P.margin.contrast

end Price
end Renderer

end PressureFeedback.ApertureScript

end

end OAI.MathematicalPhysics.NavierStokes

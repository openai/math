module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape.Orbit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Pact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Teller
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Gallery
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.StagecastCash
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KLinear

/-!
# Costuming the bridge cells

Dress the track for the relay.
Here checking one take at a time (`Stagecast.Unary`) and
pairing the matching track (`Stagecast.Era`).

Playing a single cell:

* `Act`: a prepared track with paint and lamp, at a particular
  toll. We get these given the year tests and finances (`pay`);
  they give us `Take.Solo` and echoes.
* Longitude window, deck echoes, reprise. Headings and phases
  at meetings; wings in costume.

Then `Chord` etc. for playing against the matching track on
a consecutive year.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open Ultra ZoomCalc DSL Silo Stave Stage
open scoped Matrix

open scoped KArith
open Lantern Lens

section Costume
open scoped ZoomCalc.KLinear

variable [Zoom]

/-! ## Echo motifs

Paint and launch comparison for the whole plane, not just through paint visibility. A shift in
labels, preserving ruling parameter. We use this both for general
symmetry (`reprise`) and in deck shifts (giving us `Echo` and `Dub`).
-/

def hop (j : Launch K) (a : Coord K) : Coord K := (a.1 + j, a.2)

lemma hop_eq (j : Launch K) (a : Coord K) : hop j a = a + (j, 0) :=
  Prod.ext rfl (add_zero _).symm

/-- Compared to `Half.reprise`, through all labels.
For `Dub` we also gave ourselves the knit and fine shifts globally. -/
structure Motif (f g : Half K) (i : Rotate.Iso) (ratio : K) (j : Launch K) (loop : Prop) : Prop where
  launch (l) : f.bare.EchoLaunch i g.bare l (l + j)
  again : loop → ∀ l, f.bare.Repeat ratio g.bare l (l + j)
  knit (l z) : g.knit (l + j + z) - g.knit (l + j) = f.knit (l + z) - f.knit l
  fine (l z) : g.fine (l + j + z) - g.fine (l + j) = f.fine (l + z) - f.fine l
  paint (a) : f.EchoPaint g a (hop j a)
  ink (a) : g.ink (hop j a) = f.ink a

lemma Motif.reprise {f g i ratio j loop int} (m : Motif f g i ratio j loop)
    (hl : int → loop) (width : K) : f.reprise i int ratio (fun _ => width) (fun _ => width) g j :=
  fun l u _ => ⟨m.paint (l, u), m.launch l, fun k => m.again (hl k) l, rfl⟩

lemma Motif.echo {f i ratio j loop} (m : Motif f f i ratio j loop) (a) :
    f.Echo a (hop j a) where
  snd := rfl
  light u := (m.paint (a.1, u)).light.symm
  flag := (m.paint a).flag.symm
  haze _ := ((m.paint a).haze _).symm
  mark _ := ((m.paint a).mark _).symm
  ink u := (m.ink (a.1, u)).symm
  shine := (m.paint a).shine.symm
  canvas := (m.paint a).canvas.symm
  hinge := (m.paint a).hinge.symm
  plus u := (m.paint (a.1, u)).plus.symm
  minus u := (m.paint (a.1, u)).minus.symm

lemma Motif.dub {f} {r : Gear} {j loop} (m : Motif f f .ident r.ratio j loop)
    (hl : loop) (l) : f.bare.Dub r l (l + j) where
  launch := by
    refine ⟨0, fun x _ => ?_⟩
    rw [add_sub_cancel_left, (m.launch x).point, (m.launch x).lead, (m.launch x).j]
    simp
  fringe := (m.launch l).fringe
  q := (m.launch l).q.symm
  p := (m.launch l).p.symm
  theta := by rw [← neg_sub]; exact (m.again hl l).theta.neg
  knit i := by rw [← neg_sub]; exact ((m.again hl l).knit i).neg
  mask := by rw [← neg_sub]; exact (m.again hl l).mask.neg
  knit_shift _ := (m.knit ..).symm
  fine_shift _ := (m.fine ..).symm

lemma int_sign {x : K} (h : IntK x) (e : Bool) : IntK (Wing.sign e * x) :=
  (show IntK (Wing.sign e : K) from by cases e; exact .one; exact IntK.one.neg).mul h

lemma turned_deck {k} (hk : IntK k) : turned 0 (k * (2 * K.pi)) :=
  ⟨by simp, by simpa only [mul_div_cancel_right₀ _ turn_ne]⟩

lemma decode_hop (s : K) (e) (t z) (a) :
    dec s e (hop (jump e t z) a) = shift t z (dec s e a) := by
  rw [hop_eq, dec_shift]

/-! ## Helpers (label size and single-spark certainty) -/

section
open scoped TrigBox
variable {q : Q K} {e : Bool}

lemma abs_sign (e : Bool) : |(Wing.sign e : K)| = 1 := by cases e <;> simp [Wing.sign]

open scoped ZoomCalc.Ferry in
lemma time_shift {p : Plate} {x : Q K} {ε}
    (s : p.Position (Wing.sign e) ε q x) (tiny : ε ≤ 1) (l : |q 3| ≤ 3) :
    |q 0| ≤ |x 0| + 30 := by
  let u := p.spanK (Wing.sign e * x 3)
  let c := Wing.sign e * K.sqrt 27 * u
  have sq : |(K.sqrt 27 : K)| ≤ 6 := by ferry []; trigbox []
  have near : |u - q 3| ≤ 1 := (s.near (i := 3) (by decide)).trans tiny
  have step : |x 0 - c - q 0| ≤ 1 := (s.near (i := 0) (by decide)).trans tiny
  have bu : |u| ≤ 4 := by klinear [near, l]
  have bc : |c| ≤ 6 * 4 := by
    rw [abs_mul, abs_mul, abs_sign, one_mul]
    exact mul_le_mul sq bu (abs_nonneg _) (by norm_num)
  klinear [step, bc]

open ZoomCalc.Cart ZoomCalc.BigZ
open scoped ZoomCalc.Ferry in
lemma size_enc [GenericTheory] {s r} (small : |s| ≤ 1)
    (h : ∀ j, |q j| ≤ r) : size (enc s e q) ≤ r := by
  have root : (1 : K) ≤ |K.sqrt 27| ∧ (1 : K) ≤ |K.sqrt 3| := by ferry []; constructor <;> trigbox []
  rw [size_prod, size_k, max_le_iff, size_pi_le_iff]
  refine ⟨fun j => ?_, h 3⟩
  rw [size_k]
  fin_cases j <;> simp [enc, abs_div, abs_sign, abs_mul]
  · exact (div_le_self (abs_nonneg _) root.1).trans (h 0)
  · exact h 1
  · exact (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) root.2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) small).trans (h 2))

end

lemma certain {z : K → K} (p : ∀ t ∈ delta, ExactPrice 0 (z t)) :
    Spark.Certain 0 z := ⟨0, p, by simp⟩

/-! ## Assignments -/

variable [Request] [Design] [Forecast]

lemma az {b : Brochure} {r v w t z} (h : CanSpin b r v w t z) :
    Sym.Az b v w t z := by
  by_cases hz : z = 0
  · subst z
    exact ⟨h.1, by simpa using h.2.1.x, by simpa using h.2.1.ζ, by simpa using h.2.1.a⟩
  obtain ⟨-, l, r⟩ := h.2.2 hz
  refine ⟨h.1, ?_, ?_, ?_⟩ <;> rw [l, r] <;> intros <;> rfl

lemma rev {b : Brochure} {r v w} (h : CanRev b r v w) :
    Sym.Rev b v w := ⟨h.1, h.2.2.1, h.2.2.2⟩

variable [Block] [Tube] [Grain] [Screen]

open Veil

def band (b : Brochure) := b.hall.d ^ s 630

def wing (i : Track) (g : Stick) (b : Brochure) (e : Bool) (v : K) : Half K :=
  dress b.hall.s e (veil i b e v) (bulb g b e v)

def outfit (i : Track) (g : Stick) (b : Brochure) (t : Toll) (short : Bool) : Costume K :=
  ⟨gear g b t, b.nom, short, wing i g b, cleared (gear g b t)⟩

/-- A prepared track at a snapshot: gear of the tuned pencil
(`Stick`); lamp and chart (parameter `w`); paint
(width fee `h`) and checks; decoding costs and budget. -/
structure Act (i : Track) (g : Stick) (b : Brochure) (t : Toll) (w h : ℝ) : Prop where
  glow : Glows g b w
  lit : Lit g b t
  chimes : Chimes g b b
  follows : Follows g b
  paint : Veil.Year i g b h
  dom (e v) {q} : q ∈ g.plate.slab 0 →
    physical b.hall.s ((bulb g b e v).run q) ∈ AxK.polarDom
  small : |b.hall.s| ≤ 1
  rent : 0 ≤ h
  room : h ≤ ask (gear g b t)
  spin : Low (ask (gear g b t) - h) b.hall.s
  η : 0 ≤ t.η
  card : (shadowCard b.print).hall = b.hall
  read_s : Reads b.hall.s b.print.hall.s
  read_band : Reads (band b) (b.print.hall.d ^ Block.s 630)
  band_ok :
    let x := band b
    let a := ask (gear g b t)
    0 < x ∧ Price (-a) x ∧ Low a x
  cap : t.cap ≤ t.charge
  charge : 0 < t.charge
  pitch : t.charge < (gear g b t).pitch
  deep : 100 * (gear g b t).pitch < depth b

/-- A seat within the slab. Need not be painted. For a mate
we ask that it's strictly within its hemisphere. -/
structure Usable (g : Stick) (b : Brochure) (e : Bool) (v : K) (a : Coord K) : Prop where
  slab : dec b.hall.s e a ∈ g.plate.slab 0
  sign : g.plate ≠ .eq → 0 < Wing.sign e * (bulb g b e v).run (dec b.hall.s e a) 3

variable {i : Track} {t : Toll} {w h : ℝ}

namespace Act

section Track

variable {g : Stick} {b : Brochure}
  (d : Act i g b t w h)
  {e e' : Bool} {v : K} {a a' : Coord K}

local notation "f" => wing i g b
local notation "m" => veil i b
local notation "Qe" => dec b.hall.s
local notation "U" => Usable g b

include d

lemma ask_nn : 0 ≤ ask (gear g b t) := d.rent.trans d.room

lemma ready : g.plate.Ready := (d.glow.shape false 0).ready

lemma cancel (e a) : enc b.hall.s e (Qe e a) = a := enc_dec d.spin.ne_zero _ _

lemma tau_eq (e v) : (f e v).tau = Lantern.tau g b := d.glow.tau e v

lemma mask (e v) : Mask (m e v).P := mask_P (d.paint.good e v)

lemma wavelength (e v) : 0 < (f e v).tau ∧ (f e v).tau ≤ 1 / 100 := by
  have fit := (d.lit e).fit v
  refine ⟨fit.tau_pos, ?_⟩
  have cheap : High 0 ((f e v).tau) := fit.tau.price.high (d.charge.trans d.pitch)
  have h := cheap.abs_lt (ExactPrice.real (c := 1 / 100) (by norm_num)).low
  exact (le_abs_self _).trans (by simpa [map_ofNat] using h.le)

lemma of_p {r} (hr : r ∈ levels) (ha : 0 < (m e v).P r (Qe e a)) : U e v a :=
  ⟨inset ((d.paint.good e v).slab hr ha), fun n =>
    lt_of_lt_of_le (by norm_num) ((d.paint.good e v).wing hr ha n)⟩

lemma of_ink (ha : 0 < (f e v).ink a) : U e v a := d.of_p ash ha

lemma of_light (ha : 0 < (f e v).light a) : U e v a := d.of_p light ha

lemma of_mark {j} (ha : 0 < (f e v).mark j a) : U e v a := d.of_p mark ha

lemma of_haze {j} (ha : 0 < (f e v).haze j a) : U e v a := d.of_p flag ha

omit d [Block] [Grain] in
lemma visible (ha : (f e v).Visible a) : 0 < (f e v).flag a := ha.elim (fun h => h.choose_spec) id

lemma tag_pos {j} (ha : 1 / 10 < (f e v).win.tag j a) :
    0 < (m e v).P 41.5 (Qe e a) ∧ |Qe e a 1 - midpoint j| ≤ 2.5 :=
  let ⟨n, z⟩ := parts ((d.mask e v).bound tagged _) (lt_trans (by norm_num) ha)
  ⟨n, panel_pos z⟩

lemma check (ha : (f e v).Check a) : (f e v).ink a = 1 := by
  rcases ha with u | ⟨_, j⟩
  · exact (d.mask e v).nested ash flag (by norm_num) (visible u)
  · exact (d.mask e v).nested ash tagged (by norm_num) (d.tag_pos j).1

lemma of_check (ha : (f e v).Check a) : U e v a :=
  d.of_ink (by rw [d.check ha]; exact zero_lt_one)

/-- Position from the slab chart. -/
lemma pos (ha : Qe e a ∈ g.plate.slab 0) :
    (f e v).win.pos a = cart b.hall.s ((bulb g b e v).run (Qe e a)) := by
  have n := d.glow.pos ha e v
  rw [d.cancel] at n
  exact n

/-! ## Motifs from the chime data -/

lemma theta (l) :
    (f e v).shot.theta l = (bulb g b e v).half.fringe.tile l / Lantern.tau g b := by
  rw [← d.tau_eq e v]
  rfl

lemma theta_raw (a : Coord K) :
    (f e v).shot.theta a.1 = tile b.hall.s e (bulb g b e v) (Qe e a) / Lantern.tau g b := by
  rw [tile, d.cancel, d.theta]

lemma tile_az {v' r z} (h : Sym.Az b v v' r z) (l) :
    (bulb g b e v').half.fringe.tile (l + jump e r z) - (bulb g b e v).half.fringe.tile l =
      Wing.sign e * (bulb g b e v).gain * refrain g r z :=
  let ⟨_, _, ch⟩ := chime_az d.chimes h e
  (ch l).tile

lemma pitch_int {r z} (j : turned r z) :
    IntK (Wing.sign e * (bulb g b e v).gain * refrain g r z / Lantern.tau g b) := by
  rw [mul_assoc, mul_div_assoc]
  apply int_sign
  simpa only [div_mul_cancel₀ _ turn_ne] using d.glow.pitch e v _ _ j.1 j.2

section

local notation "L" => Bulb.half (bulb g b e v)
variable {v' : K}
local notation "R" => Bulb.half (bulb g b e' v')
local notation "ρ" => b.slip.leaflet.ratio g.cell

lemma motif {r z tk} {I : Rotate.Iso} {n : Net} (hn : n.Fits g b)
    (ch : ∀ l, Chime L R l (l + jump e r z) I.pos I.m tk (n.shift * jump e r z 1))
    (hθ : turned r z → IntK (tk / Lantern.tau g b))
    (eq : ∀ a, Match (m e v) (m e' v') (Qe e a) (Qe e' (hop (jump e r z) a))) :
    Motif (f e v) (f e' v') I ρ (jump e r z) (turned r z) := by
  let j := jump e r z
  have knit (l d) : (R).knit (l + j + d) - (R).knit (l + j) = (L).knit (l + d) - (L).knit l := by
    simp only [hn.knit, hn.knit_add, add_sub_cancel_left]
  have fine (l d) : (R).fine (l + j + d) - (R).fine (l + j) = (L).fine (l + d) - (L).fine l := by
    simp only [hn.fine, hn.fine_add, add_sub_cancel_left]
  refine ⟨?_, ?_, knit, fine, ?_, fun a => (eq a).P ash⟩
  · intro l
    refine ⟨(ch l).point, (ch l).lead, (ch l).j, (ch l).q, (ch l).p, ?_,
      .of_forall (knit l), .of_forall (fine l)⟩
    rw [add_sub_cancel_left]
    change (L).fringe.Match (R).fringe l _
    refine ⟨0, fun k _ => ?_⟩
    unfold Geod.Fringe.probe
    rw [(ch k).tilt, (ch k).focus, (ch k).bias,
      sub_eq_iff_eq_add.mp (ch k).tile, sub_eq_iff_eq_add.mp (ch l).tile, add_sub_add_left_eq_sub,
      sub_eq_iff_eq_add.mp (ch k).base, sub_eq_iff_eq_add.mp (ch l).base, add_sub_add_left_eq_sub]
  · intro loop l
    constructor
    · change IntK ((f e' v').shot.theta _ - (f e v).shot.theta l)
      rw [d.theta, d.theta, ← sub_div, (ch l).tile]
      exact hθ loop
    · intro k
      change IntK ((R).knit _ k - (L).knit l k)
      rw [hn.knit, hn.knit, hn.knit_add, Pi.add_apply, add_sub_cancel_left]
      exact hn.knit_int loop e k
    · change IntK (ρ * (R).fringe.base _ + (R).fine _ - (ρ * (L).fringe.base l + (L).fine l))
      rw [add_sub_add_comm, ← mul_sub, (ch l).base, hn.fine, hn.fine, hn.fine_add, add_sub_cancel_left]
      exact hn.mask_int loop e
  · intro a
    exact {
      haze := fun _ => (eq a).P flag
      mark := fun _ => (eq a).P mark
      flag := (eq a).P flag
      light := (eq a).P light
      shine := (eq (a.1, 0)).L shine
      plus := congrArg forward (eq a).dial
      minus := congrArg backward (eq a).dial
      canvas := (eq a).P canvas
      hinge := congrArg shutter (eq a).dial
    }

lemma motif_az {r z} (h : Sym.Az b v v' r z) (e) :
    Motif (f e v) (f e v') (.az r z) ρ (jump e r z) (turned r z) := by
  obtain ⟨_, n, ch⟩ := chime_az d.chimes h e
  refine d.motif n ch d.pitch_int (fun a => ?_)
  rw [decode_hop]
  exact d.paint.az h e _

lemma motif_rev (h : Sym.Rev b v v') (e) :
    Motif (f e v) (f (!e) v') .rev ρ 0 True := by
  obtain ⟨_, n, ch⟩ := chime_rev d.chimes h e
  rw [← jump_zero e, show True = turned 0 0 by simp [turned]]
  refine d.motif (tk := 0) n (by simpa only [jump_zero, add_zero, Pi.zero_apply, mul_zero]) (by simp) ?_
  intro a
  rw [jump_zero, hop, add_zero, dec_flip]
  exact d.paint.rev h e _

end

/-! ## Within a wing: deck shifts -/

lemma deck_motif {k} (hk : IntK k) (e v) :
    Motif (f e v) (f e v) .ident (gear g b t).ratio (jump e 0 (k * (2 * K.pi))) True := by
  have motif := d.motif_az (d.follows.deck v hk) e
  rw [iso_deck hk, eq_true (turned_deck hk)] at motif
  exact motif

lemma same (ha : Qe e a ∈ g.plate.slab 0) (ha' : Qe e a' ∈ g.plate.slab 0) :
    (f e v).win.pos a = (f e v).win.pos a' ↔
      ∃ k, IntK k ∧ a' = hop (jump e 0 (k * (2 * K.pi))) a := by
  rw [d.pos ha, d.pos ha', d.follows.same _ _ ha ha']
  constructor
  · rintro ⟨k, hk, mv⟩
    refine ⟨k, hk, ?_⟩
    rw [← d.cancel e a', mv, enc_shift, d.cancel, hop_eq]
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, decode_hop ..⟩

lemma pos_jump (ha : Qe e a ∈ g.plate.slab 0) {k} (hk : IntK k) :
    (f e v).win.pos a = (f e v).win.pos (hop (jump e 0 (k * (2 * K.pi))) a) :=
  (d.same ha (by rw [decode_hop]; exact ha)).mpr ⟨_, hk, rfl⟩

lemma same_wing (ha : Qe e a ∈ g.plate.slab 0) (ha' : Qe e a' ∈ g.plate.slab 0)
    (eq : (f e v).win.pos a = (f e v).win.pos a') :
    (f e v).bare.Dub (gear g b t) a.1 a'.1 ∧ (f e v).Echo a a' := by
  obtain ⟨k, hk, rfl⟩ := (d.same ha ha').mp eq
  have motif := d.deck_motif hk e v
  exact ⟨motif.dub trivial _, motif.echo a⟩

/-! ## Meetings in either wing -/

lemma across [AxK.Theory] (ha : U e v a) (ha' : U e' v a')
    (eq : (f e v).win.pos a = (f e' v).win.pos a') :
    IntK (Wing.sign e * (f e v).shot.theta a.1 - Wing.sign e' * (f e' v).shot.theta a'.1)
      ∧ ∀ j, (f e v).mark j a = (f e' v).mark j a' := by
  rcases show e' = e ∨ e' = (!e) by cases e <;> cases e' <;> simp with he | he <;> subst e'
  · rw [← mul_sub]
    have same := d.same_wing ha.slab ha'.slab eq
    exact ⟨int_sign same.1.theta e, same.2.mark⟩
  have edge : g.plate = .eq :=
    meet_eq (d.dom e v ha.slab) (d.dom _ v ha'.slab)
      ((d.pos ha.slab).symm.trans (eq.trans (d.pos ha'.slab))) fun n => ⟨ha.sign n, ha'.sign n⟩
  let c := enc b.hall.s (!e) (back (Qe e a))
  have idc : Qe (!e) c = _ := dec_enc d.spin.ne_zero (!e) (back (Qe e a))
  have hc : Qe (!e) c ∈ g.plate.slab 0 := by rw [idc]; exact slab_back edge ha.slab
  have ha₀ : Qe e a ∈ Plate.eq.slab 0 := edge ▸ ha.slab
  have opp := d.glow.opposite edge v
  obtain ⟨p, j⟩ := d.same_wing hc ha'.slab (by
    rw [← eq, d.pos hc, d.pos ha.slab, idc, opp.run ha₀])
  constructor
  · have turn : (f e v).shot.theta a.1 = -(f (!e) v).shot.theta c.1 := by
      rw [d.theta_raw, d.theta_raw, idc, opp.tile ha₀, neg_div, neg_neg]
    rw [turn, mul_neg, ← neg_mul, ← sign_flip, ← mul_sub]
    exact int_sign p.theta _
  · intro i
    rw [← j.mark]
    change (m e v).P _ (Qe e a) = (m (!e) v).P _ (Qe (!e) c)
    rw [idc, d.paint.opposite edge mark]

lemma duo [AxK.Theory] (v) : Half.Duo (gear g b t) (fun e => f e v) where
  disjoint h := by cases h
  agree eq ha ha' := (d.across
    (d.of_check (.inl (.inr ha)))
    (d.of_check (ha'.imp_left Or.inr)) eq).1

/-! ## Longitude window checks -/

lemma growth [GenericTheory] (ha : (f e v).win.Tagged a) :
    Cart.size a ≤ (1 + |(f e v).win.pos a 0| + (f e v).tau⁻¹) ^ 2 := by
  have slab := (d.of_check (.inr ha)).slab
  have la := slab_width d.ready slab
  have p := d.wavelength e v
  have e₁ : 100 ≤ (f e v).tau⁻¹ :=
    (le_inv_comm₀ (by norm_num) p.1).mpr (by rw [← one_div]; exact p.2)
  rw [d.pos slab]
  let x := (bulb g b e v).run (Qe e a)
  change _ ≤ (1 + |x 0| + _) ^ 2
  refine le_trans (?_ : Cart.size a ≤ |x 0| + 30)
    (le_trans (by karith [e₁]) (le_self_pow₀ (by klinear [e₁]) (by decide)))
  rw [← d.cancel e a]
  apply size_enc d.small
  intro j
  have sh := d.glow.shape e v
  fin_cases j
  · exact time_shift (sh.pos slab) (sh.tiny.2.trans (by norm_num)) la
  · obtain ⟨k, hk⟩ := ha
    have md : |midpoint k| ≤ 2 := by unfold midpoint; split <;> norm_num
    change |Qe e a 1| ≤ _
    klinear [md, (d.tag_pos hk).2]
  · change |Qe e a 2| ≤ _
    klinear [slab.1]
  · exact la.trans (by klinear)

lemma cover (ha : (f e v).Visible a) :
    ∃ a' j, (f e v).win.pos a = (f e v).win.pos a' ∧ 9 / 10 ≤ (f e v).win.tag j a' := by
  obtain ⟨k, j, hk, top⟩ := exists_panel (Qe e a 1)
  let a' := hop (jump e 0 (k * (2 * K.pi))) a
  refine ⟨a', j, d.pos_jump (d.of_check (.inl ha)).slab hk, ?_⟩
  have pos : 0 < (f e v).flag a' :=
    ((d.deck_motif hk e v).echo a).flag ▸ visible ha
  change 9 / 10 ≤ (m e v).P _ (Qe e a') * panel j (Qe e a' 1)
  rw [(d.mask _ _).nested tagged flag (by norm_num) pos]
  unfold a'
  rw [decode_hop]
  change 9 / 10 ≤ 1 * panel j (Qe e a 1 + k * (2 * K.pi))
  rw [top]; norm_num

lemma unique {j} (ha : 1 / 10 < (f e v).win.tag j a) (ha' : 1 / 10 < (f e v).win.tag j a')
    (eq : (f e v).win.pos a = (f e v).win.pos a') : a = a' := by
  obtain ⟨k, hk, rfl⟩ := (d.same (d.of_check (.inr ⟨_, ha⟩)).slab (d.of_check (.inr ⟨_, ha'⟩)).slab).mp eq
  have n := (d.tag_pos ha').2
  rw [decode_hop] at n
  change |Qe e a 1 + k * (2 * K.pi) - midpoint j| ≤ _ at n
  rw [little hk (by klinear [n, (d.tag_pos ha).2]), zero_mul, jump_zero, hop, add_zero]

/-! ## Putting the wings in costume -/

lemma flash (ha : Qe e a ∈ g.plate.slab 0) (v) :
    ∃ c, BrightShot c (gear g b t) (fun w => (f e w).bare) v a :=
  let ⟨c, _, h⟩ := (d.lit e).bright
  ⟨c, d.cancel e a ▸ h ha v⟩

lemma groom [GenericTheory] (e v) : (f e v).Groom (gear g b t) :=
  let mk := d.mask e v
  { fit := (d.lit e).fit v
    seat := fun ha => (d.flash (d.of_ink (positive ha)).slab v).choose_spec.seat
    grid := fun _ => (d.lit e).grid v _
    aperture := apertures _ (d.paint.good _ _) d.ask_nn d.ready
    between := through _ (d.paint.good _ _) light
    light := fun _ => mk.bound light _
    flag := fun _ => mk.bound flag _
    haze := fun _ _ => mk.bound flag _
    mark := fun _ _ => mk.bound mark _
    tag := fun _ _ => fades_mul (mk.bound tagged _) (panel_fade ..)
    haze_light := fun _ _ => mk.nested flag light (by norm_num)
    haze_mark := mk.nested flag mark (by norm_num)
    flag_mark := mk.nested flag mark (by norm_num)
    mark_light := fun _ _ _ => mk.nested mark light (by norm_num)
    plain := fun h => by cases h
    check := d.check
    echo := fun ha ha' eq => (d.same_wing (d.of_check ha).slab (d.of_check ha').slab eq).2
    dub := fun ha ha' eq => (d.same_wing (d.of_light ha).slab (d.of_light ha').slab eq).1
    cover := d.cover
    unique := fun _ => d.unique
    growth := d.growth }

lemma broad [GenericTheory] [ArcTheory] [ElemTheory] (e) : Half.Broad (gear g b t) (f e) := by
  have W := d.paint.wide e
  have fade (z : K × Q K) := (d.paint.good e z.1).dial z.2
  have mask {r} (hr : r ∈ levels) := cut_in d.spin d.room e (wide_P W hr)
  have dial {k} (pk : Price 0 k) (c) :=
    cut_in d.spin d.room e (dial_cut W.dial fade pk c)
  exact {
    groom := d.groom e
    platform := (d.lit e).platform
    atSeat := fun ha => (d.flash (d.of_ink (positive ha)).slab _).choose_spec.atSeat
    thread := fun _ => (d.lit e).thread ..
    tag := fun _ => wide_mul (mask tagged)
      (cut_in d.spin d.room e (panel_wide d.rent _))
    ink := mask ash
    light := mask light
    flag := mask flag
    mark := fun _ => mask mark
    haze := fun _ => mask flag
    canvas := mask canvas
    hinge := dial (Price.ofNat 5) _
    plus := wide_sub_const (dial (Price.ofNat 10) _) _
    minus := dial (Price.ofNat 10) _
    shine := launch (cut_in d.spin d.room e (W.L shine))
  }

lemma sharp (e) : Half.SharpThrough (gear g b t) (f e) := by
  intro v a ha
  have n : 0 ≤ (gear g b t).η := d.η
  have flash := (d.flash (d.of_light ha).slab v).choose_spec
  exact ⟨fun p => (flash.cost p).mono (by linarith), flash.jac.mono (by linarith)⟩

/-! ## Poses -/

lemma head (ha : Qe e a ∈ g.plate.slab 0) :
    (f e v).shot.head 0 a = (f e v).guide.heading a := by
  have r := (d.follows.facts ha e v).1
  rw [d.cancel] at r
  exact r

lemma time (ha : Qe e a ∈ g.plate.slab 0) (v) :
    ExactPrice 0 ((f e v).shot.time a) := by
  rw [Shot.time, d.head ha]
  exact (d.flash ha v).choose_spec.time

lemma norm (ha : Qe e a ∈ g.plate.slab 0) (v) :
    ExactPrice 0 ((f e v).shot.norm a) := by
  have core : (f e v).shot.core a = (f e v).guide.jac a := by
    have r := (d.follows.facts ha e v).2.1
    rw [d.cancel] at r
    exact r
  have sh := (d.flash ha v).choose_spec
  obtain ⟨_, pos⟩ := sh.seat.pos
  rw [Shot.norm, Shot.gradient, core,
    show (f e v).shot.chart.pos a = (f e v).guide.Z a from pos (by simp)]
  exact sh.square

lemma sep (ha : Qe e a ∈ g.plate.slab 0) (v) :
    ExactPrice 0 ((f e v).shot.separation a) :=
  (d.flash ha v).choose_spec.separation

lemma cut (path : K → K) (short e a) :
    Spark.Cut 0 short (f e ∘ path) a where
  norm hs := certain (fun u hu => d.norm (d.of_mark (positive (hs u hu))).slab _)
  time l := certain (fun u hu => d.time (d.of_light (positive (l u hu))).slab _)
  rate := by simp
  tilt := by simp
  gain := by simp

end Track

/-! ## In a take (actual stick of the track) -/

variable [PiecerAll] [Checked] {a : Take}
  (m : Act i (stick i) a.b t w h) (p : Plays i a)

include m p

lemma half : a.half = wing i (stick i) a.b := by
  funext e v
  rw [Take.half, p.decks_eq, buildK, m.card]
  rfl

lemma band_eq : a.band = fun _ _ => band a.b := by
  funext v
  rw [Take.band, p.decks_eq, buildK, m.card]
  rfl

lemma port : (a.stave 0).port = K.real (Tube.port (stick i)) := by
  rw [Take.stave, m.half p]
  exact m.glow.port false 0

lemma costume : a.costume t = outfit i (stick i) a.b t a.short := by
  have tiled : a.role.tiled = true := by rw [p.role]; unfold role; split <;> rfl
  rw [Take.costume, Take.gear, p.cell, tiled, m.half p,
    show (wing i (stick i) a.b false 0).port = _ from m.glow.port false 0]
  rfl

lemma splendid : Splendid (a.costume t) := by
  rw [m.costume p]
  intro v x e _ c _
  exact m.cut v a.short e c

theorem solo [AxK.Theory] [GenericTheory] [ArcTheory] [ElemTheory] : a.Solo t := by
  constructor
  · rw [m.costume p, m.band_eq p]
    refine ⟨rfl, m.broad, m.duo, m.glow.metric, ?_, ?_⟩
    · exact ⟨(fun _ => a.b.print.hall.d ^ s 630), fun _ _ _ _ => m.read_band⟩
    · intro _ _ _ _
      exact ⟨m.band_ok.1, m.band_ok.2.1, m.band_ok.2.2, Hol.const _⟩
  · rw [m.costume p]; exact fun _ => m.sharp
  · intro e v; rw [Take.tau, p.cell, m.half p]
    exact m.glow.tau e v
  · intro v l hl e
    simp only [p.raw, m.half p]
    exact dress_render e m.read_s m.spin.ne_zero (m.paint.render hl e) (m.glow.render hl e)
  · intro v l _
    simp only [p.raw, m.band_eq p]
    exact fun _ _ _ _ => m.read_band

lemma spin_take {v v' r z} (h : a.CanSpin v v' r z) :
    a.Spin v v' r z (fun e => jump e r z) := by
  intro e
  rw [m.half p, m.band_eq p, Take.ratio, p.cell, Bool.xor_false]
  refine (m.motif_az (az h) e).reprise ?_ _
  rintro ⟨k, rfl⟩
  exact ⟨k, by simp⟩

theorem reprise : a.Reprise where
  spin _ _ _ _ h := ⟨_, m.spin_take p h⟩
  rev _ _ h := ⟨0, fun e => by
    rw [m.half p, m.band_eq p, Take.ratio, p.cell, Bool.xor_true]
    exact (m.motif_rev (Drape.rev h) e).reprise id _⟩

theorem refresh {a' : Take} {t' w' h'} (n : Act i (stick i) a'.b t' w' h')
    (p' : Plays i a') : a.Refresh a' where
  port := (m.port p).trans (n.port p').symm
  crop eq _ _ _ := .of_eq (by rw [m.half p, n.half p', eq]; exact fun _ => rfl)
    (by rw [m.band_eq p, n.band_eq p', eq])

end Act

end Costume

/-!

# Successive bridge pencils on the same track

Duet criteria for the aligned pair of the bridge year and
its neighbor (or mate and corresponding mate). We use the
weak clause. On the second pencil we roll a constant multiple
of its tile, using the first wavelength and the gain ratio.

To compare, take a *shadow* on the first pencil --- solve
for the same spacetime point on the nearby slab; this is
done in unwrapped coordinates. The shadow needn't be lit!
It has excellent accuracy in direction, normalized tile and label.
If there is also a lit representative, we can compare to
the shadow exactly, including up to integral phases.

Importantly, on a lit second ray, we can test the marking
level of its shadow (near 1) by looking at the launch-mask
level on the first slab, at the *same* label as the second.
Thus the test result won't change along the lit ray.

-/

section Interaction

variable [Zoom]

/-! ## Some helpers -/

open Spark

lemma near_pos {x : K} (h : NearOne x) : 0 < x :=
  lt_of_lt_of_le (by simpa using K.real_strictMono (by norm_num : (0 : ℝ) < 1 / 2)) (h (1 / 2) (by norm_num))

lemma near_perturb {x y : K} (h : NearOne x) (e : High 0 (x - y)) : NearOne y := by
  intro t ht
  obtain ⟨u, lo, hi⟩ := exists_between ht
  have step : x - y ≤ K.real u - K.real t := by
    rw [← map_sub]
    have hs := sub_pos.mpr lo
    have hp : 0 < K.real (u - t) := by simpa using K.real_strictMono hs
    exact (le_abs_self _).trans ((e.abs_lt (ExactPrice.real hs.ne').low).le.trans (abs_of_pos hp).le)
  karith [step, h u hi]

lemma near_iff {x y : K} (e : High 0 (x - y)) : NearOne x ↔ NearOne y :=
  ⟨fun h => near_perturb h e, fun h => near_perturb h e.sub_symm⟩

/-- Price of the change in normalized direction. -/
lemma dir_cost {x y : K4} {p : ℝ} (pos : 0 < p)
    (d : Price (10 * p) (x - y)) (size : Price (-p) x)
    (hx : Low 0 (x 0)) (hy : Low 0 (y 0)) :
    Price (4 * p) ((x 0)⁻¹ • x - (y 0)⁻¹ • y) := by
  rw [← sub_add_sub_cancel _ ((y 0)⁻¹ • x),
    ← sub_smul, ← smul_sub, inv_sub_inv' hx.ne_zero hy.ne_zero]
  have e : Price (10 * p) (y 0 - x 0) := (show Price _ (x 0 - y 0) from d.apply 0).sub_symm
  exact ((((hx.inv.mul e).mul hy.inv).smul size).mono (by linarith)).add
    ((hy.inv.smul d).mono (by linarith))

lemma dir_eq {x y : K4} {e j}
    (m : (Wing.sign e : K) • x = (Wing.sign j : K) • y) :
    (x 0)⁻¹ • x = (y 0)⁻¹ • y := by
  have aux (a : K4) (b : Bool) :
      let z := (Wing.sign b : K) • a
      (a 0)⁻¹ • a = (z 0)⁻¹ • z := by cases b <;> simp [Wing.sign]
  rw [aux x e, aux y j, m]

lemma enc_cost [GenericTheory] {s : K} {q q' : Q K} (small : |s| ≤ 1) {p} (d : Price p (q' - q)) (e) :
    Price p (enc s e q' - enc s e q) := by
  rw [← sub_add_cancel q' q, enc_add, add_sub_cancel_right]
  exact Cart.price_size.mp ((Cart.price_size.mpr d).of_le (Cart.size_nonneg _)
    (size_enc small (BigZ.abs_apply_le_size _)))

open Geod in
lemma heading_fair [ShootAPI] [ArcTheory] {h w} {d : Guide K} {a} (r : d.Ready h w a) :
    FairZ (2 * Geod.fee h) a d.heading := by
  have hz : FairZ (Geod.fee h) a (fun b => d.Z b - d.Z a) := r.ride_fair.fst.fst
  rw [← add_zero (2 * _)]
  refine (hz.dif_fair (FairZ.const₀ (a := (0, 1)) (Price.zero.pair Price.one))).congr ?_
  intro b hb
  have k := (hz.center (disc_anti (by karith [hz.nonneg]) hb)).holAt.hasDifZ (0, 1)
  have l := k.add (HasDifZ.const (d.Z a))
  simp only [sub_add_cancel, add_zero] at l
  exact l.difZ.symm

/-- Shape consequence: adjust label to an extremely small displacement. -/
lemma retarget [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]
    {p : Plate} {σ ε} {m : Q K → Q K} (sh : p.Shape σ ε m)
    {q} (hq : q ∈ p.slab 0.001) {x r} (pos : 0 < r) (d : Price r (x - m q)) :
    ∃ q' ∈ p.slab 0, m q' = x ∧ Price r (q' - q) := by
  obtain ⟨h, e⟩ := sh.root_spec (sh.porch_disc (Plate.slab_mono (by karith) hq) le_rfl (d.high pos))
  exact ⟨_, h, e, (sh.price h (Plate.slab_mono (by karith) hq)).mp (by rw [e]; exact d)⟩

/-! ## Costs, direction and mask motion on a single Act -/

variable [Request] [Design] [Forecast] [Tube]

/-- Gain of a year (any setting). -/
def gain (g : Stick) (b : Brochure) := (bulb g b false 0).gain

variable [Block] [Grain] [Screen]
  {g : Stick} {i : Track} {t : Toll}
  {e j : Bool} {v : K} {a a' : Coord K}

def tempo (g : Stick) (b : Brochure) := gain g b / tau g b

/-- On z, roll the signed tile phase using y's tempo (including the
special case z=y, when it's just signed theta). -/
def bond (g : Stick) (y z : Brochure) (j : Bool) : Spark.Bond K :=
  ⟨true, fun v l =>
    Wing.sign j * tempo g y / gain g z * (bulb g z j v).half.fringe.tile l⟩

namespace Act

variable {b : Brochure} {w h : ℝ} (m : Act i g b t w h)
local notation "F" => wing i g b
local notation "k" => Gear.pitch (gear g b t)

include m

lemma gain_eq (e v) : (bulb g b e v).gain = gain g b := m.glow.gain ..

lemma gain_cost : ExactPrice 0 (gain g b) := by
  have ⟨l, u⟩ := m.glow.tuned false 0
  refine ⟨(Price.ofNat 2).of_le ((by norm_num : (0 : K) ≤ 0.5).trans l) u, ?_⟩
  have cheap : ExactPrice 0 (0.5 : K) := by
    norm_num
    simpa [map_ofNat] using (ExactPrice.real (c := 1 / 2) (by norm_num))
  exact cheap.low.of_abs_le ((le_of_eq (abs_of_pos (by norm_num))).trans (l.trans (le_abs_self _)))

lemma pitch_pos : 0 < k := m.charge.trans m.pitch

lemma seam : ask (gear g b t) ≤ k := calc
  _ ≤ t.charge := by
    change t.charge / _ ≤ t.charge
    karith [m.charge]
  _ ≤ k := m.pitch.le

lemma tau_cost : ExactPrice k (tau g b) := by
  rw [← m.tau_eq false 0]
  exact ((m.lit false).fit 0).tau

lemma coincide (ha : Usable g b e v a) (hb : Usable g b j v a')
    (eq : (F e v).win.pos a = (F j v).win.pos a') :
    (F e v).shot.dir a = (F j v).shot.dir a' := by
  apply dir_eq (e := e) (j := j)
  rw [m.head ha.slab, m.head hb.slab]
  have meet := m.follows.meet ha.slab hb.slab
    (fun n => ⟨ha.sign n, hb.sign n⟩) (by rw [← m.pos ha.slab, ← m.pos hb.slab]; exact eq)
  rw [m.cancel, m.cancel] at meet
  exact meet

lemma heading [Geod.ShootAPI] [ArcTheory] (ha : dec b.hall.s e a ∈ g.plate.slab 0) (v) :
    FairZ k a (F e v).guide.heading := by
  obtain ⟨_, r⟩ := (m.flash ha v).choose_spec.seat.guide
  refine (heading_fair r).mono ?_
  refine le_trans ?_ m.pitch.le
  change 2 * (10 ^ 10 * (t.charge / 10 ^ 75)) ≤ t.charge
  karith [m.charge]

lemma tempo_cost : Price (-k) (tempo g b) := by
  simpa [tempo] using m.gain_cost.price.div m.tau_cost.low

lemma normalized_move [GenericTheory] (e v)
    {q q'} (hq : q ∈ g.plate.slab 0) (hq' : q' ∈ g.plate.slab 0)
    {r} (d : Price r (q' - q)) :
    let n := normalized b.hall.s e (bulb g b e v)
    Price r (n q' - n q) := by
  dsimp only [normalized]
  rw [← sub_div, m.gain_eq]
  have z := (Price.ofNat 10).mul (Cart.price_size.mpr d)
  have p := z.of_abs_le ((m.glow.tile_lip e v hq hq').trans (le_abs_self _))
  simpa using p.div m.gain_cost.low

lemma mark_move [ArcTheory] (e v short) {q : Q K}
    (d : Price (depth b) (dec b.hall.s e a - q)) :
    High 0 ((F e v).mark short a - (veil i b e v).P 42.2 q) := by
  have fr : FairZ h (v, q) (fun z => (veil i b e z.1).P 42.2 z.2) :=
    ⟨m.rent, (wide_P (m.paint.wide e) mark).hol _, fun x _ =>
      (fades_price ((m.mask e x.1).bound mark x.2)).mono (neg_nonpos.mpr m.rent)⟩
  have cost : Price (depth b) ((v, dec b.hall.s e a) - (v, q)) :=
    Price.pair (by simp) d
  have cheap := m.room.trans m.seam
  exact (fr.price_sub (cost.high (by karith [cheap, m.deep, m.pitch_pos])) cost).high
    (by karith [cheap, m.deep, m.pitch_pos])

/-! ## Roll rules -/

lemma roll_self (l) :
    Wing.sign e * (F e v).shot.theta l = (bond g b b e).roll v l := by
  rw [m.theta]
  dsimp only [bond, tempo]
  field_simp [m.gain_cost.low.ne_zero]

lemma roll_jump (y : Brochure) {v' r c} (sz : Sym.Az b v v' r c) (l) :
    (bond g y b e).roll v' (l + jump e r c) - (bond g y b e).roll v l =
      tempo g y * refrain g r c := by
  dsimp only [bond]
  rw [← mul_sub, m.tile_az sz, m.gain_eq]
  field_simp [m.gain_cost.low.ne_zero]
  cases e <;> simp [Wing.sign]

lemma roll (y : Brochure) (a : Coord K) :
    (bond g y b e).roll v a.1 =
      Wing.sign e * tempo g y * normalized b.hall.s e (bulb g b e v) (dec b.hall.s e a) := by
  rw [normalized, tile, m.cancel, m.gain_eq, ← mul_div_assoc, mul_div_right_comm]
  rfl

end Act

/-! ## Interaction -/

structure Chord (i : Track) (g : Stick) (y z : Brochure) (t : Toll) (w h w' h' : ℝ) : Prop where
  Y : Act i g y t w h
  Z : Act i g z t w' h'
  hall : y.hall = z.hall
  stable : Abides g y z
  gate (e v q) : 0 < (veil i z e v).P 42.4 q → (veil i y e v).G 42.2 q = 1

variable {y z : Brochure} {w h w' h' : ℝ} (m : Chord i g y z t w h w' h')

local notation "F" => wing i g y
local notation "G" => wing i g z
local notation "Qy" => dec y.hall.s
local notation "Qz" => dec z.hall.s
local notation "B" => bond g y z
local notation "k" => Gear.pitch (gear g y t)
local notation "ry" => bulb g y
local notation "rz" => bulb g z
local notation "fees" => cleared (gear g y t) + cleared (gear g z t)

namespace Chord

include m

lemma agree {v' r c} (sy : Sym.Az y v v' r c) (sz : Sym.Az z v v' r c) (l l') :
    Wing.sign e * ((F e v').shot.theta (l + jump e r c) - (F e v).shot.theta l) =
      (B j).roll v' (l' + jump j r c) - (B j).roll v l' := by
  rw [mul_sub, m.Y.roll_self, m.Y.roll_self, m.Y.roll_jump y sy, m.Z.roll_jump y sz]

lemma reroll (ha : Qz j a ∈ g.plate.slab 0) (ha' : Qz j a' ∈ g.plate.slab 0)
    (eq : (G j v).win.pos a = (G j v).win.pos a') :
    IntK ((B j).roll v a.1 - (B j).roll v a'.1) := by
  obtain ⟨n, hn, rfl⟩ := (m.Z.same ha' ha).mp eq.symm
  dsimp only [hop]
  rw [← m.agree (e := j) (m.Y.follows.deck v hn) (m.Z.follows.deck v hn) 0]
  exact int_sign ((m.Y.deck_motif hn j v).again trivial 0).theta _

lemma fees_nn : 0 ≤ fees := by
  change 0 ≤ t.charge / _ + t.charge / _
  karith [m.Y.charge]

lemma wide : UniformZ (fees) (Function.uncurry (B j).roll) := by
  have c := (m.Z.lit j).platform.tile
  have r : bid (gear g z t) ≤ fees := by
    change t.charge / _ ≤ t.charge / _ + t.charge / _
    karith [m.Z.charge]
  exact ⟨(LiftsOn.const _).mul c.lifts,
    fun x => (Hol.const _).mul ((c.hol x).mono (disc_anti r))⟩

lemma sparkles (j s s') : Sparkles (outfit i g y t s) (outfit i g z t s') j (B j) := by
  intro path x e a b ha hb
  refine ⟨fun h => (by cases h), fun h => (by cases h), fun _ l _ =>
    certain (fun u hu => m.Y.sep (m.Y.of_light (positive (l u hu))).slab _), ?_⟩
  intro _ _
  have th : Arc (fun u => (F e (path u)).shot.theta (a u).1) := by
    simp only [m.Y.theta, div_eq_mul_inv]
    exact ha.stamp.2.mul (Arc.const _)
  exact ((Arc.const _).mul th).sub ((Arc.const _).mul hb.stamp.2)

/-! ## Shadow on the first pencil -/

variable {b c : Coord K}

/-- Match a second slab label in the interior to a first label
with the same unwrapped position --- possible by the shape and
stability of the chart. -/
lemma shadow [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]
    (hb : Usable g z j v b) (inner : Qz j b ∈ g.plate.slab 0.001) :
    ∃ c, Usable g y j v c ∧
      (F j v).win.pos c = (G j v).win.pos b ∧ Price (depth y) (Qy j c - Qz j b) := by
  obtain ⟨r, hr, pos, d⟩ := retarget (m.Y.glow.shape j v)
    inner (by karith [m.Y.pitch_pos, m.Y.deep]) (m.stable.run j v hb.slab)
  let c := enc y.hall.s j r
  have dec_c : Qy j c = r := dec_enc m.Y.spin.ne_zero j r
  have loc : Qy j c ∈ g.plate.slab 0 := dec_c.symm ▸ hr
  have hit : (ry j v).run (Qy j c) = (rz j v).run (Qz j b) := by rw [dec_c, pos]
  refine ⟨c, ⟨loc, by rw [hit]; exact hb.sign⟩, ?_, by rw [dec_c]; exact d⟩
  rw [m.Y.pos loc, m.Z.pos hb.slab, hit, m.hall]

section
variable (hb : Usable g z j v b) (hc : Usable g y j v c)
  (d : Price (depth y) (dec y.hall.s j c - dec z.hall.s j b))

include hb hc d

/-- Direction at the shadow has excellent agreement. -/
lemma aligned [GenericTheory] [ArcTheory] [Geod.ShootAPI] :
    Price (4 * k) ((F j v).shot.dir c - (G j v).shot.dir b) := by
  unfold Shot.dir Shot.time
  refine dir_cost m.Y.pitch_pos ?_ ?_ (m.Y.time hc.slab _).low (m.Z.time hb.slab _).low
  · have dc := (enc_cost m.Y.small d j).sub_symm
    rw [m.Y.cancel] at dc
    have step := (m.Y.heading hc.slab v).price_sub
      (dc.high (by karith [m.Y.pitch_pos, m.Y.deep])) dc
    have vel := m.stable.velocity j v hb.slab
    rw [m.Z.cancel] at vel
    rw [m.Y.head hc.slab, m.Z.head hb.slab]
    exact (step.sub_symm.mono (by karith [m.Y.pitch_pos, m.Y.deep])).sub_trans
      (vel.sub_symm.mono (by karith [m.Y.pitch_pos, m.Y.deep]))
  · rw [m.Y.head hc.slab]
    exact (m.Y.heading hc.slab v).price

/-- Normalized tiles have excellent agreement; therefore slipping from first year
to roll at the shadow has the requested accuracy. -/
lemma even [GenericTheory] :
    High t.cap (slip j (F j v) ((B j).roll v) c b) := by
  rw [slip, m.Y.roll_self, m.Y.roll, m.Z.roll, ← mul_sub]
  have shift := m.Y.normalized_move j v hb.slab hc.slab d
  have near := shift.sub_trans (m.stable.tile j v hb.slab).sub_symm
  exact (((sign_price j).mul m.Y.tempo_cost).mul near).high
    (by karith [m.Y.cap, m.Y.pitch, m.Y.pitch_pos, m.Y.deep])

end

variable [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory]

/-- High mark read from launch level. -/
lemma mark_iff [AxK.Theory] (s : Bool) (l : Bright ((G j v).light b)) :
    HighMark s (fun e => F e v) ((G j v).win.pos b) ↔
      NearOne ((veil i y j v).L 42.2 (Qz j b)) := by
  have p := positive l
  have inner := (m.Z.paint.good j v).slab light p
  obtain ⟨c, hc, eq, d⟩ := m.shadow (m.Z.of_light p) inner
  have move := m.Y.mark_move j v s d
  rw [Veil.P, m.gate j v _ p, mul_one] at move
  rw [← near_iff move]
  refine ⟨?_, fun h => ⟨_, _, eq, h⟩⟩
  rintro ⟨e, a, eqa, h⟩
  rwa [← (m.Y.across (m.Y.of_mark (near_pos h)) hc (eqa.trans eq.symm)).2]

lemma holds [AxK.Theory] (s : Bool) : Holds s (fun e => F e v) (G j v) := by
  rintro ⟨l, u⟩ ⟨_, u'⟩ eq ha hb
  cases eq
  rw [m.mark_iff s ha, m.mark_iff s hb,
      ← (m.Y.paint.good j v).label mark _ u']
  exact id

lemma weak [Geod.ShootAPI] (e j v) : Weak (fees) k (F e v) (G j v) where
  sep ha _ _ := (m.Y.sep (m.Y.of_light (positive ha)).slab v).low.mono m.fees_nn
  dir ha hb eq := by
    have p := m.Z.of_light (positive hb)
    obtain ⟨c, hc, hit, d⟩ := m.shadow p ((m.Z.paint.good j v).slab light (positive hb))
    rw [m.Y.coincide (m.Y.of_light (positive ha)) hc (eq.trans hit.symm)]
    exact m.aligned p hc d

lemma rolled [AxK.Theory] (s s' e j v) :
    Rolled t.cap s s' e (F e v) (G j v) ((B j).roll v) where
  phase ha hb eq := by
    have p := m.Z.of_haze (positive hb)
    obtain ⟨c, hc, hit, d⟩ := m.shadow p ((m.Z.paint.good j v).slab flag (positive hb))
    refine ⟨_, (m.Y.across (m.Y.of_mark (positive ha)) hc (eq.trans hit.symm)).1, ?_⟩
    rw [slip, sub_sub_sub_cancel_left]
    exact m.even p hc d
  agree _ hb _ hb' eq :=
    m.reroll (m.Z.of_haze (positive hb)).slab (m.Z.of_haze (positive hb')).slab eq.symm

lemma pledge [Geod.ShootAPI] [AxK.Theory] (s s' j) :
    Pledge (outfit i g y t s) (outfit i g z t s') j (B j) where
  strong h := by cases h
  weak _ e v := m.weak e j v
  tiled _ := rfl
  roll _ := m.wide
  rolled _ e v := m.rolled s s' e j v
  holds _ _ := m.holds s

end Chord

theorem Chord.duet [PiecerAll] [Checked]
    [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [Geod.ShootAPI] [AxK.Theory]
    {a b : Take} (m : Chord i (stick i) a.b b.b t w h w' h')
    (l : Plays i a) (r : Plays i b) (j) :
    a.Duet b t j (bond (stick i) a.b b.b j) where
  pledge := by
    rw [m.Y.costume l, m.Z.costume r]
    exact m.pledge ..
  sparkles := by
    rw [m.Y.costume l, m.Z.costume r]
    exact fun _ _ _ _ => m.sparkles _ _ _
  concord _ _ _ _ _ ha hb := by
    refine ⟨_, _, m.Y.spin_take l ha, m.Z.spin_take r hb, ?_⟩
    intro e _ _ _ _ _
    rw [m.Y.half l]
    exact m.agree (az ha) (az hb) ..

end Interaction

/-!
# Assembly

From the two sets of tests and orbital theory.
-/

variable [Request] [Design] [Forecast] [Block] [Grain]
  [Tube] [Screen] [PiecerAll]
  [Aperture] [Vista] [Bell] [Rider] [Single] [PaidLantern] [OrbitalTheory] [Cash]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]
  {p : Province}

/-- At the toll paid by a take, we can light any track. -/
theorem pay (hp : p.OK) {a : Stagebill} (ha : a.OK p) {k : Take} {t}
    (bill : k.Pays a t) (i) :
    Act i (stick i) k.b t (cost a) (Veil.fee a) := by
  rw [bill.eq]
  let g := stick i
  have lamp := PaidLantern.ok hp g (board.ready i)
  have audit := Cash.audit hp ha
  have m := audit.means (bill.eq ▸ bill.fees : Fees t a.i a.b.slip a.w k.crop k.role.rank)
  have c := audit.capital
  have T := c.tailored
  have dw := Calendar.dw_nonneg
  have n : 10 ^ 99 * (cost a + a.b.slip.fee.deep) < t.charge := by
    unfold cost
    eprice [m.charge, T.deep_finer, T.deep_pos, ha.nonneg, dw, c.η, c.Δ]
  have η : 0 ≤ t.η := by eprice [m.η, dw]
  have gl := lamp.glows ha
  have cash : Budget a t := by
    refine ⟨by karith [n, T.deep_pos], ?_, η⟩
    rcases m.fee with h | ⟨-, h⟩ <;> rw [h]
    · exact η
  have coins : a.b.hall.Coins Calendar.dw := ha.hall.symm ▸ hp.conditions.coins
  have cost_nn : Calendar.dw * Block.s 650 ≤ cost a := le_add_of_nonneg_right ha.nonneg
  have total : 0 < cost a + a.b.slip.fee.deep := by eprice [cost_nn, dw, T.deep_pos]
  have charge : 0 < t.charge := lt_trans (by positivity) n
  have ask_eq : ask (gear g a.b t) = t.charge / 10 ^ 58 := rfl
  have pitch_eq : (gear g a.b t).pitch = a.b.slip.year.pen g.cell 20000 := rfl
  have pitch : t.charge < (gear g a.b t).pitch := by
    rw [pitch_eq]
    karith [c.pitch g.cell, charge, m.upper]
  refine {
    glow := gl
    lit := lamp.lit ha t cash
    chimes := lamp.chimes ha ha rfl
    follows := (OrbitalTheory.orbital hp lamp).follows ha
    paint := (Single.tests hp i).year ha
    dom := fun e v _ h => dome hp ha h e v gl
    small := by
      have k := spin hp ha
      rw [abs_of_pos k.1]; exact k.2.trans (by norm_num)
    rent := mul_nonneg (by positivity) total.le
    room := by rw [ask_eq]; unfold Veil.fee; karith [n, total]
    spin := ?_
    η := η
    card := by rw [ha.card]; exact ha.hall.symm
    read_s := ha.edition.link.s
    read_band := ha.edition.link.d.pow _
    band_ok := ?_
    cap := by karith [charge, m.cap_charge]
    charge := charge
    pitch := pitch
    deep := ?_
  }
  · apply coins.s.low.mono
    rw [ask_eq]
    unfold Veil.fee
    eprice [n, cost_nn, T.deep_pos, dw]
  · have k := coins.d.pow (s 630)
    refine ⟨k.pos, k.price.mono ?_, k.low.mono ?_⟩
    · rw [ask_eq]
      eprice [dw, charge]
    · rw [ask_eq]
      eprice [n, cost_nn, T.deep_pos, dw]
  · rw [pitch_eq]
    unfold depth
    eprice [(a.b.slip.year.width_bounds (Year.penPage g.cell) 20000).2, a.b.slip.pos]

lemma can_pay (hp : p.OK) {a : Take} (hv : a.Valid p) (i) :
    ∃ t w h, Act i (stick i) a.b t w h := by
  obtain ⟨j, w, e⟩ := hv.event
  have hs : (⟨j, a.b, w⟩ : Stagebill).OK p := e
  exact ⟨_, _, _, pay hp hs ⟨hv.plays, rfl, .inl ((Cash.audit hp hs).base ..)⟩ i⟩

/-- Same cell, so `Versus` is always comparing across years. -/
theorem chord (hp : p.OK) {n : Ensemble} (hn : n.OK p)
    {d d' a b t} (vs : Versus n d a d' b) {i} (l : Plays i a) (r : Plays i b)
    (pl : a.Pays (n.day d) t) (pr : b.Pays (n.day d') t) :
    Chord i (stick i) a.b b.b t (cost n.y) (Veil.fee n.y) (cost n.z) (Veil.fee n.z) := by
  rcases vs with ⟨_, lt, _⟩ | ⟨pair, rfl, rfl, _⟩
  · rw [l.cell, r.cell] at lt
    exact (lt_irrefl _ lt).elim
  · refine ⟨pay hp hn.y pl i, pay hp hn.z pr i, ?_, ?_, ?_⟩ <;> rw [pl.eq, pr.eq]
    · exact hn.y.hall.trans hn.z.hall.symm
    · exact (PaidLantern.ok hp (stick i) (board.ready i)).abides hn
    · exact (Single.tests hp i).gate hn pair

end

variable [Checked] [ArcTheory] [GenericTheory] [AxK.Theory] [ElemTheory]

section
variable [AlmanacTables] [Zoom] [Desk] [Calendar]

theorem score {r : Role} (hr : Part r) : r.Score where
  live := by
    intro p hp s hs a eq t ht
    obtain ⟨i, m⟩ := findPlays (eq.symm ▸ hr) ht.plays
    exact (pay hp hs ht i).solo m
  reprise := by
    intro p hp a eq hv
    obtain ⟨i, m⟩ := findPlays (eq.symm ▸ hr) hv.plays
    obtain ⟨_, _, _, b⟩ := can_pay hp hv i
    exact b.reprise m
  refresh := by
    intro p hp a b eq k ha hb
    obtain ⟨i, m⟩ := findPlays (eq.symm ▸ hr) ha.plays
    have n : Plays i b := ⟨k.role.symm.trans m.role, k.color.symm.trans m.col⟩
    obtain ⟨_, _, _, x⟩ := can_pay hp ha i
    obtain ⟨_, _, _, y⟩ := can_pay hp hb i
    exact x.refresh m y n

end

public theorem dressed : Dressed where
  bridge := score (Or.inl rfl)
  mate := score (Or.inr rfl)

public theorem perform [IntegrationTheory] [Geod.Theory] : Performance where
  surveyed := by
    intro _ _ _ _ p s _ _ i a _ m _ v
    left
    simp only [Take.half, Take.band, m.decks_eq]
    exact ⟨fun _ => rfl, rfl⟩
  splendid := by
    intro _ _ _ _ p s hp hs i a _ m ht _
    exact (pay hp hs ht.pays i).splendid m
  same := by
    intro _ _ _ _ p g hp hg d a d' b i _ vs m n _ _ j
    exact ⟨_, fun _ ha hb => (chord hp hg vs m n ha hb).duet m n j⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Relay.Bridge.Drape.dressed
  SmoothBranching.ADS.Ext.Relay.Bridge.Drape.perform

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Bridge.Drape

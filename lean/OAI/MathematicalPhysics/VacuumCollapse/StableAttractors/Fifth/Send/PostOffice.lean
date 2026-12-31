module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthSendInstalled
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.Watermark

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFitOps
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotCap
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send.PrintSep
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

/-!
# Proof of sender programmability

Conclusion of the programmable-sender argument. We instantiate the
pricing rules of Currency, then aggregate by address and wire through
the actual hardware.

* `card` / `postcard`: letters bearing a spot's text. `drop`: exact
  treelike receipt. `reading`: a low report at a gate. Estimates
  using Lane: in particular, at the p cap, `reading_postcard` hits
  the target accuracy (matches zero); it uses the extra ink price twice.
* `Shot`: a spot at a print cell. Pair its two receipts (`duet`).
  - For one-fast scenarios (`Framed`), the low remainder has a
    sharpened cap and plots in slide tests; hence `Solo`, to use
    the extra ink price twice again.
  - This works at the shoulder cap on each beam alone, and at the joint
    cap for one fast beam clashing with a bias-only beam (this case
    exploiting face price to fourth order).
  - The `Twin` valuation prices the remaining rectangle (both fast):
    thus at the p cap, the low remainder hits its target (`Shot.rendered`).
* `bundle`: pile of all the spots' postcards. On an early fibre
  there can be many; at most one seen per sample (`Selected`,
  `split_response`). Thus the low reports of the whole pile
  cost enough through order s, and print inputs are still just
  sums of individual shots' inputs, to powers. In the print response
  different shots separate by tube geometry. All this takes place
  when the background caps are already at p.
* `Office`: global program certification. Thus start with any
  admissible higher caps, carrying prices down until the
  p-cap calculations apply.

`Transmit` assembles the hypotheses.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

set_option autoImplicit false

open scoped EvRW Price

open Ep Lane
open scoped Accelerate FastAdditive Like

/-- The setup estimates needed for `programmable`. -/
public class Post [Epoch] : Prop where
  glass : Glass
  vault : Vault
  letter : LetterKit
  lane : Kit
  printers : Printers

attribute [local instance] Post.glass Post.vault Post.letter Post.lane Post.printers

variable [Epoch]
variable {x y : ℝ} {k b : Bool} {c : Tint} {s : ℋ Spot}
  {i : ℋ Fibre} {n : ℋ ℤ} {C : ℋ Cell}
  {A : ℋ Setting} {L : ℋ Letter}
  {R : ℋ Report}
  {J : ℋ Glyph} {U : ℋ (ℝ → Glyph)} {δ : ℋ ℝ}

/-! ## Fixed-letter estimates -/

omit [Epoch] in
theorem extend_band (h : LetterBand x L) (hxy : x ≤ y) : LetterBand y L :=
  ⟨fun u => (h.msg u).mono hxy le_rfl, h.mask.mono hxy le_rfl⟩

theorem top_p [Ladder] : p ≤ flashTop := by unfold flashTop; pay

/-- At a gate, the low report. -/
def reading (k : Bool) (R : Report) (i : Fibre) (n : ℤ)
    (L : Letter) (A : Setting) : CTenF :=
  R L A.1 (A.drive k i n)

/-- The exact receipt of the tree, in physical prices. -/
def drop [Cur] (k : Bool) (i : Fibre) (n : ℤ)
    (L : Letter) (A : Setting) : HTrace :=
  letterOut i L A.1 n (A.drive k i n)

section
variable [Ladder]

theorem Valid.input (ha : Valid k y A) (hx : Permit k x) (hl : LetterBand x L)
    (lo : x ≤ y) (hi : y ≤ ceiling) :
    Input y L A.1 (A.drive k i n) :=
  ⟨⟨hx.e_le.trans lo, hi⟩, extend_band hl (hx.hi.trans top_p),
    extend_band hl lo, ha.lf, ha.drive _ _⟩

theorem Valid.input_p (ha : Valid k p A) (hl : LetterBand p L) : Input p L A.1 (A.drive k i n) :=
  ha.input .top hl le_rfl (by pay)

theorem Route.p (r : Route k) : Valid k p (r.atCap p) :=
  r.at_meter .top

theorem Ribbon.input {P : ℋ (ℝ → Setting)} (ha : Ribbon k ceiling P)
    (hx : Permit k x) (hl : LetterBand x L) :
    InputPlot (fun _ => L) (fun t => (P t).1) (fun t => (P t).drive k i n) where
  ok _ ht := (ha.at_t _ ht).input hx hl hx.le_ceiling le_rfl
  text u := (hl.msg u).plots_const _
  mask := hl.mask.plots_const _
  lf := ha.lf
  drive := ha.drive _ _

theorem reading_meter (hr : ReportLaw C k R) (hx : Permit k x) (hl : LetterBand x L) :
    Meter C k x (reading k R i n L) where
  bd ha := (hr.band (ha.input hx hl hx.le_ceiling le_rfl)).bd.mono (by pay [stamp_fee k])
  plot ha := hr.plot (ha.input hx hl)
  range := hx
  cap lo hi ha := (hr.band (ha.input hx hl lo hi)).cap
end

/-! ## Single-postcard lettering -/

def shield [Cur] (s : Spot) (b : Bool) : Glyph :=
  if s.loom.sender then pad (r/2) (spotY s b) else 1

/-- Letter when the fast text is J (bias fixed, mask wide, identically 1 if early). -/
def card [Cur] (s : Spot) (b : Bool) (J : Glyph) : Letter :=
  ⟨fun u => if u then J else bias s b, shield s b⟩

/-- Postcard as actually sent. -/
abbrev postcard [Cur] (s : Spot) (b : Bool) : Letter :=
  card s b (ink s b)

theorem uses_beam (hs : Spot.Ready c s) (b : Bool) : Uses c.sender (s.loom.beam b) :=
  ⟨hs.loom.mono (fun h => beam_mem_fibres.mpr h),
    hs.sender.mono fun h => (Loom.sender_beam ..).trans h⟩

omit [Epoch] in
theorem late {i : Fibre} (h : i.doubled) : i.sender := by
  cases i <;> simp [Fibre.doubled, Fibre.sender] at *

omit [Epoch] in
theorem unit_good : Glyph.Good x letterFloor 1 :=
  Token.Target.one.mono le_rfl (by norm_num [letterFloor])

section
variable [Ladder]

theorem shield_good : Glyph.Good e letterFloor (shield s b) := by
  by_cases h : Ev s.loom.sender
  · exact (pad_good (w := r/2) (Y := spotY s b)).mono (by pay) (by unfold letterFloor; pay)
      |>.congr (h.mono fun h => (ite_eq_left h).symm)
  · exact unit_good.congr ((Ev.not_iff.mpr h).mono fun h => (ite_eq_right h).symm)

theorem bias_low : Glyph.Good e letterFloor (bias s b) :=
  bias_good.mono (by pay) (by unfold letterFloor; pay)

theorem band_bias : LetterBand (front k) (card s b 0) :=
  extend_band ⟨fun | false => bias_low | true => .zero, shield_good⟩ (front_bounds k).1

namespace Lit

variable (hj : Lit c s b J)
include hj

theorem letter : LetterBand c.x (card s b J) := by
  have hx := (Permit.tint c).e_le
  exact ⟨fun | false => bias_low.mono hx le_rfl
             | true => hj.good.mono le_rfl (by unfold letterFloor; pay),
    shield_good.mono hx le_rfl⟩

theorem label : LetterBand p (card s b J) :=
  extend_band hj.letter (Permit.tint c).hi

theorem footprint (u : Bool) : Covers r (spotY s b) ((card s b J).text u) := by
  cases u
  · exact bias_covers
  · exact hj.covers.mono (by pay)

theorem unit (u : Bool) (y z : ℋ (X 3)) (h : K.Bd (-m/2) (z-y))
    (hn : ¬ K.Negl ((card s b J).text u y)) :
    K.Negl ((card s b J).mask z - 1) := by
  have hy : K.Bd (-r) (y - spotY s b) := by_contra fun ha => hn (hj.footprint u y ha)
  have hz : K.Bd (-r) (z - spotY s b) :=
    ((h.mono (by pay)).add hy).congr (.all (sub_add_sub_cancel ..))
  refine Scale.Negl.zero.congr ?_
  evt [pad_one (hz.fine (by pay) (d := r/2))] with hp
  simp only [card, shield]
  split <;> simp only [hp, sub_self, Pi.one_apply]

theorem brief [DabKit] (hs : Spot.Ready c s) :
    Brief (s.loom.beam b) (spotY s b) (card s b J) where
  small := (DabKit.law hs 0).small b
  text u z h := hj.footprint u z (fun hz => h (hz.mono (by pay)))
  mask hd z h := by
    have hh : Ev s.loom.sender := hd.mono fun hd => by simpa only [Loom.sender_beam] using late hd
    refine (Covers.pad (w := r/2) (Y := spotY s b) z (fun hz => h (hz.mono (by pay)))).congr ?_
    evt [hh] with hh
    simp only [card, shield, ite_eq_left hh]

end Lit

/-! ## One-fast test at a gate -/

/-- Range where we need the sharpened caps and movement tests. -/
structure Window (c : Tint) (y : ℝ) : Prop where
  lo : c.shoulder ≤ y
  lt : y < c.x

theorem shoulder_window (c : Tint) : Window c c.shoulder :=
  ⟨le_rfl, by pay [c.margin]⟩

theorem Window.permit (h : Window c y) : Permit c.sender y :=
  ⟨(shoulders c).1.trans h.lo, h.lt.le.trans (Permit.tint c).hi⟩

theorem Spin.scan (h : Spin c s b δ U) (hs : Spot.Ready c s)
    (hy : Window c y) (hδ : K.Fine y δ) (ha : Valid c.sender y A) :
    Scan y (s.fastDir b) δ (fun t => card s b (U t)) A.1 (A.drive c.sender i n) where
  range := ⟨hy.permit.e_le, hy.permit.hi⟩
  ok _ ht := (ha.mono hy.permit.hi).input_p (h.at_t _ ht).label
  fixed := Ev.all fun _ => ⟨rfl, rfl⟩
  bias := bias_low.mono hy.permit.e_le le_rfl
  mask := shield_good.mono hy.permit.e_le le_rfl
  lf := ha.lf
  drive := ha.drive _ _
  bd := (hs.dir b).bd
  screen_pos := (hs.dir b).screen_pos
  screen_lo := (hs.dir b).screen_lo
  fine := hδ
  reads := fun _ hv he => h.spark _ (hv.mono hy.lo) he
  frozen := fun _ ht _ hv he => (h.at_t _ ht).spark _ (hv.mono hy.lo) he

theorem reading_solo (hs : Spot.Ready c s) (hr : ReportLaw C c.sender R) :
    Solo C c s b c.shoulder (fun J => reading c.sender R i n (card s b J)) where
  meter hj := (reading_meter hr (.tint c) hj.letter).lower (shoulder_window c).permit
    (fun _ lo hi _ ha => (hr.scan (hj.spin.scan hs ⟨lo, hi⟩ .zero ha)).2 0 .zero)
  quiet := reading_meter hr .bot band_bias
  spin {_} ha {_} hδ {_} h := (hr.scan (h.scan hs (shoulder_window c)
    (hδ.fine (by pay [c.margin])) ha)).1

end

theorem reading_postcard [Post] (hs : Spot.Ready c s) (r : Route c.sender)
    (hr : ReportLaw C c.sender R) :
    Matches C (reading c.sender R i n (postcard s b) (r.atCap p)) 0 :=
  (reading_solo hs hr).one r hs

/-! ## A single spot at print -/

structure Shot (c : Tint) (s : ℋ Spot) (C : ℋ Cell) : Prop where
  ready : Spot.Ready c s
  over : OverPrint C c.sender

section
variable [Cur]

/-- One spot, one beam: receipt that reaches print. -/
def singleDrop (k : Bool) (s : Spot) (n : ℤ) (b : Bool) (J : Glyph) : Setting → HTrace :=
  drop k (s.loom.beam b) n (card s b J)

def stream (k : Bool) (s : Spot) (n : ℤ) (b : Bool) (J : Glyph) (A : Setting) : Feed :=
  strand s b (singleDrop k s n b J A)

/-- Print inputs for the spot. -/
def duet (k : Bool) (s : Spot) (n : ℤ) (A : Setting) : Feed :=
  stream k s n false (ink s false) A + stream k s n true (ink s true) A

end

theorem Parcel.strand {g : ℋ HTrace} (hg : Disk C (strand s b g)) :
    Parcel C (s.loom.beam b).gate 0 (strand s b g) := by
  refine ⟨hg.mono le_rfl (by price), ?_⟩
  evt []
  intro k hk
  exact Pi.single_eq_of_ne hk _

namespace Shot

local notation "stream₀" => (stream c.sender s C.ep)

variable [Post] (h : Shot c s C)
include h

theorem law (b : Bool) : ReceiptLaw c.sender (s.loom.beam b) C.ep :=
  Kit.receipt (uses_beam h.ready b) C.ep

theorem load_at (hx : Permit c.sender x) (hl : LetterBand x (card s b J)) :
    Load C c.sender x (stream₀ b J) where
  range := hx
  stock lo hi ha := .strand ((h.law b).safe (ha.input hx hl lo hi))
  plot ha := .strand ((h.law b).plot (ha.input hx hl))

theorem load (hj : Lit c s b J) : Load C c.sender c.x (stream₀ b J) :=
  h.load_at (.tint c) hj.letter

variable {Y : ℋ (X 3)}

theorem near (hj : Lit c s b J) (ha : Valid c.sender p A)
    (hn : ¬ Near (r/2) s b Y) (j : ℋ ℤ) :
    K.Negl (singleDrop c.sender s C.ep b J A j Y) :=
  (h.law b).tube (ha.input_p hj.label) (hj.brief h.ready) _ (fun hy => hn (hy.mono (by pay))) _

/-! ## Framed slides -/

section

/-- Ingredients for the solo estimate: a loaded print input
(quiet when the fast glyph is absent); sliding motion as if
the only beams enabled are in ρ and only beam b can be fast.
The lone fast stream has this property; we can add a bias stream. -/
structure Framed (C : ℋ Cell) (c : Tint) (s : ℋ Spot) (b : Bool) (ρ : Bool → Prop)
    (S : ℋ (Glyph → Setting → Feed)) : Prop where
  load {J : ℋ Glyph} (hj : Lit c s b J) : Load C c.sender c.x (S J)
  quiet : Load C c.sender (front c.sender) (S 0)
  floats {y : ℝ} {A : ℋ Setting} {δ : ℋ ℝ} {U : ℋ (ℝ → Glyph)}
      (hy : Window c y) (ha : Valid c.sender y A)
      (hδ : K.Fine y δ) (hu : Spin c s b δ U) :
    Floats s y (r/2) ρ (· = b) (fun _ => δ) (fun t => S (U t) A)

variable {S T : ℋ (Glyph → Setting → Feed)} {ρ : Bool → Prop}

omit h [Post] in
theorem Framed.zero [Ladder] : Framed C c s b ρ (fun _ _ => 0) :=
  ⟨fun _ => .zero (.tint c), .zero .bot, fun _ _ _ _ => .zero⟩

omit h [Post] in
theorem Framed.add (hs : Framed C c s b ρ S) (ht : Framed C c s b ρ T) :
    Framed C c s b ρ (fun J A => S J A + T J A) where
  load j := (hs.load j).add (ht.load j)
  quiet := hs.quiet.add ht.quiet
  floats y a d u := (hs.floats y a d u).add (ht.floats y a d u)

theorem fast_frame (hb : ρ b) : Framed C c s b ρ (stream₀ b) where
  load hj := h.load hj
  quiet := h.load_at .bot band_bias
  floats := by
    intro y A δ U hy ha hd hu
    refine Floats.strand hb
      (fun _ _ _ ht hn => h.near (hu.at_t _ ht) (ha.mono hy.permit.hi) hn _) ?_
    intro j Y V hv he
    by_cases hn : Near (r/2) s b Y
    · exact (h.law b).scan (hu.scan h.ready hy hd ha) _ hv (he rfl hn) _ _
    refine Scale.Plot.zero.congr_negl fun t ht => ?_
    have ht' : K.Bd 0 t := ht
    have hz : K.Bd (a-r/2) (Y - (Y + t • V)) := by
      simp only [sub_add_cancel_left]
      exact (ht'.smul hv.bd).neg.mono (by pay [hy.permit.e_le])
    simpa only [zero_sub] using
      (h.near (hu.at_t t ht') (ha.mono hy.permit.hi) (fun e => hn (e.plus hz)) j).neg

theorem bias_frame {b' : Bool} (hb : ρ b') : Framed C c s b ρ (fun _ => stream₀ b' 0) where
  load _ := h.load .zero
  quiet := h.load_at .bot band_bias
  floats := by
    intro y A δ U hy ha _ _
    refine Floats.strand hb
      (fun _ _ _ _ hn => h.near .zero (ha.mono hy.permit.hi) hn _) ?_
    intro j Y V hv _
    have hg : Safe (y-a) (fee c.sender) (singleDrop c.sender s C.ep b' 0 A) :=
      (h.law b').safe (ha.input .bot band_bias hy.permit.lo hy.permit.le_ceiling)
    replace hg := (hg.rapid j).band
    rw [Scale.band_all_iff_sym, max_eq_left (by pay [hy.permit.e_le])] at hg
    exact Scale.plot_shift (fun z _ => hg z) hv

/-- Possible lowered endpoint for a framed shot: in the
one-beam case we need only be in the window; when using
both beams keep to within l of the tint cap. Thus we can
do a slide test down to this endpoint. -/
structure Entry (c : Tint) (b : Bool) (ρ : Bool → Prop) (x : ℝ) : Prop
    extends Window c x where
  target : ρ b
  narrow : (∀ b, ρ b) → c.x - x ≤ l

omit h in
theorem first (c : Tint) (b : Bool) : Entry c b (· = b) c.shoulder :=
  ⟨shoulder_window c, rfl, fun h => False.elim (by simpa using h (!b))⟩

omit h in
theorem second (c : Tint) (b : Bool) : Entry c b (fun _ => True) c.joint :=
  ⟨⟨(shoulders c).2.1, (shoulders c).2.2⟩, trivial, fun _ => by pay⟩

variable (hx : Entry c b ρ x) (hs : Framed C c s b ρ S)
include hx hs

theorem slide (lo : x ≤ y) (hi : y < c.x) (ha : Valid c.sender y A)
    (hδ : K.Fine y δ) (hu : Spin c s b δ U) :
    Slide C s c.x y (r/2) ρ (· = b) (fun _ => δ) A.1 (fun t => S (U t) A) :=
  (hs.floats ⟨hx.lo.trans lo, hi⟩ ha hδ hu).slide
    ⟨hx.lo.trans lo, hi.le⟩ (by pay) (fun g => by pay [hx.narrow g, lo])
    (by rintro _ rfl; exact hx.target) (fun _ _ => hδ) h.over.ok
    (by evt [h.over.vertex, h.ready.sender] with g f; rwa [f])
    h.ready ha.lf' (fun _ ht =>
      (hs.load (hu.at_t _ ht)).fed le_rfl (Permit.tint c).le_ceiling (ha.mono hi.le))

theorem sharpen (lo : x ≤ y) (hi : y < c.x) (ha : Valid c.sender y A)
    (hj : Lit c s b J) : (Cell.view C).Cap y (pool C A.1 (S J A)) :=
  Afterglow.print_one (h.slide hx hs lo hi ha .zero hj.spin)

theorem solo : Solo C c s b x (fun J A => pool C A.1 (S J A)) where
  meter hj := ((hs.load hj).pool_meter h.over).lower hx.toWindow.permit
    (fun _ lo hi _ ha => h.sharpen hx hs lo hi ha hj)
  quiet := hs.quiet.pool_meter h.over
  spin {_} ha {_} hδ {_} hu := Afterglow.print_plot
    (h.slide hx hs le_rfl hx.lt ha (hδ.fine (neg_lt_neg hx.lt)) hu)
    (fun _ ht => h.sharpen hx hs le_rfl hx.lt ha (hu.at_t _ ht))

theorem clash_solo (ht : Framed C c s b ρ T) :
    Solo C c s b x (fun J A => clash C A.1 (S J A) (T J A)) :=
  ((h.solo hx (hs.add ht)).sub (h.solo hx hs)).sub ((h.solo hx ht).sub (h.solo hx .zero))

end

theorem pure_solo (b : Bool) :
    Solo C c s b c.shoulder (fun J A => pool C A.1 (stream₀ b J A)) :=
  h.solo (first c b) (h.fast_frame rfl)

/-- Only beam b has fast text. For b ≠ b' we can improve
the price (see below). -/
theorem axis (b b' : Bool) :
    Solo C c s b c.joint (fun J A => clash C A.1 (stream₀ b J A) (stream₀ b' 0 A)) :=
  h.clash_solo (second c b) (h.fast_frame trivial) (h.bias_frame trivial)

/-! ## The improved price at sufficiently low settings

Here we compare an individual drop with its ideal formula, made of
one bias and one fast profile at the same settings.
-/

local notation "d₀" => (face c.sender)

/-- Ideal estimate of an individual receipt (before face price). -/
def nominal [Cur] (s : Spot) (v : Low) (n : ℤ) (b : Bool) (J : Glyph) : HTrace :=
  fundamental (lamp s v n (b, false) + bulb s v n (b, true) J)

omit h [Post] in
theorem flash_arg (A : Setting) (i : Fibre) (r : Bool) (n : ℤ) :
    (if flashUses i r then A.drive i.sender i n 1 else 0) = flashDrive A.scene i r n := by
  unfold flashDrive
  split
  next h =>
    have hl := late ((Bool.and_eq_true_iff.mp h).1)
    rw [Setting.drive, portDrive, ite_eq_left hl]
    rfl
  next => rfl

omit h [Post] in
theorem formula [Cur] (s : Spot) (A : Setting) (n : ℤ) (b : Bool) (J : Glyph) :
    let i := s.loom.beam b
    letterIdeal i (card s b J) A.1 n (A.drive i.sender i n) =
      coin (face i.sender) • nominal s A.scene n b J := by
  intro i
  rw [letterIdeal, Fintype.sum_bool, flash_arg, flash_arg, add_comm]
  have price_id : K.val ^ (-outputPrice i.sender) * K.val⁻¹ =
      coin (face i.sender) * brushUnit := by
    rw [brushUnit, ← Real.rpow_neg K.pos.le, ← mul_assoc, coin,
      ← Real.rpow_add K.pos, face, ← neg_add, sub_add_cancel]
  unfold nominal lamp bulb
  rw [← smul_add, fundamental_smul, fundamental_smul, smul_smul, smul_smul, price_id]
  rfl

/-- As with the job estimates, but here the settings are only down
to cap c.x. And drives are well-behaved on the setting disk, so
we can use the same glyph budget on both slots. -/
theorem profile (ha : Valid c.sender c.x A) (u : Bool)
    (hj : Glyph.Good c.x (-2000) J) :
    K.Rapid (c.x-a) 80 (bulb s A.scene C.ep (b, u) J) := by
  have hi := uses_beam h.ready b
  have hd := (ha.drive (s.loom.beam b) C.ep).safe.rapid 1
  have drive : K.Rapid (c.x-a) 0 (flashDrive A.scene (s.loom.beam b) u C.ep) := by
    by_cases he : Ev (flashUses (s.loom.beam b) u)
    · refine hd.congr ?_
      evt [hi.sender, he] with hh he
      rw [← flash_arg, ite_eq_left he, hh]
    · exact Scale.Rapid.zero.congr ((Ev.not_iff.mpr he).mono fun he => (ite_eq_right he).symm)
  have hf := (FlashKit.law hi.mem u C.ep).rapid
    ⟨by pay [c.margin], (Permit.tint c).hi.trans top_p, ha.lf, drive, hj⟩
  exact (hf.smul unit_mag.bd).mono le_rfl (by norm_num)

theorem standard (ha : Valid c.sender c.x A) (hj : Lit c s b J) :
    Safe (c.x-a) (d₀+30) (coin d₀ • nominal s A.scene C.ep b J) :=
  have g : Glyph.Good c.x (-2000) (bias s b) :=
    bias_good.mono (by pay [c.margin]) (by pay)
  have f := safe_fundamental ((h.profile ha (b := b) false g).add (h.profile ha (b := b) true hj.good))
  (f.smul (coin.bd d₀)).mono le_rfl (by pay)

omit h in
theorem margin (k : Bool) : face k + rebate + 30 ≤ outputPrice k + inputPrice k / 2 := by
  cases k <;> simp only [face, outputPrice, inputPrice] <;> pay

theorem gap (ha : Valid c.sender c.x A) (hj : Lit c s b J) :
    K.TrPays (d₀+rebate+30) (singleDrop c.sender s C.ep b J A - coin d₀ • nominal s A.scene C.ep b J) := by
  have hv := ha.mono ((Permit.tint c).hi.trans top_p)
  have hi := uses_beam h.ready b
  refine ((LetterKit.approx hi.mem hi.sender (extend_band hj.label top_p) hj.unit hv.lf
    C.ep (hv.drive (s.loom.beam b) C.ep)).mono (margin _)).congr ?_
  evt [hi.sender] with hh
  rw [singleDrop, drop, ← hh, formula]

/-- At these settings we can charge face price: reprice using the bare approximation. -/
theorem parcel (ha : Valid c.sender c.x A) (hj : Lit c s b J) :
    Parcel C (s.loom.beam b).gate d₀ (stream₀ b J A) := by
  have hd := (h.load hj).disk (ha.mono (Permit.tint c).le_ceiling)
  refine (Parcel.strand hd).reprice ?_
  simp only [strand, Pi.single_eq_same]
  exact (((h.gap ha hj).mono (by pay)).add (h.standard ha hj).pays).congr (.all (sub_add_cancel ..))

omit [Epoch] h [Post] in
theorem distinct {b' : Bool} (hne : b ≠ b') :
    Ev ((s.loom.beam b).gate ≠ (s.loom.beam b').gate) :=
  .all (Fibre.gate_injective.ne (Loom.beam_injective _ |>.ne hne))

/-- Thus axis clash match, via fourfold face price. -/
theorem axis_match (r : Route c.sender) {b' : Bool} (hne : b ≠ b') :
    Matches C (clash C (r.atCap p).1
      (stream₀ b (ink s b) (r.atCap p)) (stream₀ b' 0 (r.atCap p))) 0 := by
  refine (h.axis b b').on r h.ready (joint_due c) ?_
  intro J hj A ha
  have hb := ha.mono (shoulders c).2.2.le
  have bench := bench h.over (hb.beam (by pay [c.margin]))
  exact bench.clash_bd (distinct hne) (h.parcel hb hj) (h.parcel hb .zero) (face_pos _).le

/-! ## Both beams fast: inputs for rectangle pricing -/

section
variable [Cur]

/-- Testing one beam's extra attenuation factor (t). -/
def trial (c : Tint) (s : Spot) (C : Cell) (b : Bool) (t : ℝ) : Setting → Feed :=
  stream c.sender s C.ep b (t • s.glyph b)

/-- Model input before paying face price (linearized in the
attenuation factor: at low settings, harmless by lamp linearity). -/
def draft (s : Spot) (v : Low) (n : ℤ) (b : Bool) (t : ℝ) : HTrace :=
  fundamental (lamp s v n (b, false) + t • lamp s v n (b, true))

end

variable (r : Route c.sender) {t : ℋ ℝ}

omit h [Post] in
theorem model_eq [Cur] (s : Spot) (v : Low) (n : ℤ) (b : Bool) (d t : ℝ) :
    model d (full s v n) b t = strand s b (coin d • draft s v n b t) := by
  rw [draft, fundamental_add, fundamental_smul, strand_smul, strand_add, strand_smul]
  rfl

omit [Post] in
theorem job : Job c s r.ideal C.ep := ⟨h.ready, r.good⟩

theorem nominal_draft (b : Bool) (ht : K.Bd 0 t) :
    K.TrSimilar (nominal s r.ideal C.ep b (t • s.glyph b)) (draft s r.ideal C.ep b t) := by
  refine Scale.Similar.fundamental (Scale.Similar.refl.add ?_)
  have hz : K.Bd 0 (t : ℋ ℂ) := ht.mono_left (.all (by simp))
  have hh := (h.job r).smul (i := (b, true)) (h.ready.lit b).good hz.modt
  simp only [Complex.coe_smul] at hh
  exact hh

theorem knobs : Knobs C (fun b => (s.loom.beam b).gate) (full s r.ideal C.ep) :=
  fun b u => .strand ((Fed.strand (safe_fundamental ((h.job r).lamp_rapid (b, u)))).mono
    (by pay [c.margin]) (by pay))

theorem reduced (b : Bool) (ht : K.Bd 0 t) :
    Parcel C (s.loom.beam b).gate (d₀+rebate)
      (trial c s C b t r.low - model d₀ (full s r.ideal C.ep) b t) := by
  have ha := r.quiet.mono (Permit.tint c).lo
  have hj := (h.ready.lit b).smul ht
  have diff := ((h.nominal_draft r b ht).smul (coin.modt d₀)).vanish
  refine ((h.parcel ha hj).sub ((h.knobs r).model_parcel b _ ht)).reprice ?_
  simp only [stream, model_eq, Pi.sub_apply, strand, Pi.single_eq_same]
  exact ((h.gap ha hj).add (diff.pays _)).congr (.all (sub_add_sub_cancel ..))

theorem trial_plot (ha : Valid c.sender c.x A) (b : Bool) :
    StringPlot C (fun t => trial c s C b t A) := by
  have hb := h.ready.lit b
  refine ⟨fun _ ht => (h.parcel ha (hb.smul ht)).disk (face_pos _).le,
    .strand ((h.law b).plot (L := fun t => card s b (t • s.glyph b)) ?_)⟩
  have hp := Ribbon.const (ha.mono (Permit.tint c).le_ceiling)
  exact {
    ok := fun _ ht => (hp.input .top (hb.smul ht).label).ok _ ht
    text := fun
      | false => bias_low.plots_const _
      | true => (hb.good.plots_const _).smul (K.plot_id _)
    mask := shield_good.plots_const _
    lf := hp.lf
    drive := hp.drive _ _ }

/-- So on both fast trials we have face price, and at low settings
the discrepancy has even the extra rebate. Exactly what we need
for the Twin estimate. -/
theorem twin :
    Twin C c r (fun b => (s.loom.beam b).gate) (full s r.ideal C.ep) (trial c s C) where
  apart := distinct (by decide)
  knobs := h.knobs r
  load b {_} ht := h.load ((h.ready.lit b).smul ht)
  parcel {_} ha b {_} ht := h.parcel ha ((h.ready.lit b).smul ht)
  plot ha := h.trial_plot ha
  reduced b {_} ht := h.reduced r b ht

/-! ## Rendering a single spot -/

/-- Target: the spot contribution on its print interaction cell; zero otherwise. -/
def target [Cur] (k : Bool) (C : Cell) (v : Low) (s : Spot) : CTenF :=
  if C = .print k C.ep then deposit s v C.ep else 0

local notation "goal₀" => (target c.sender C r.ideal s)

theorem target_cap : (Cell.view C).Cap c.x goal₀ := by
  by_cases he : Ev (C = .print c.sender C.ep)
  · have hx : 0 ≤ c.x := by pay [c.margin]
    exact ((cell_band hx).mpr fun y _ =>
      (all_band hx).mp (h.job r).deposit_band y).cap.congr (he.mono fun e => (ite_eq_left e).symm)
  · exact View.Cap.zero.congr ((Ev.not_iff.mpr he).mono fun e => (ite_eq_right e).symm)

/-- Read off the target to powers from the mixed term. On
interaction: the portrait theorem; on leg: zero via footprint. -/
theorem target_price {z : ℋ (X 4)} (hz : (Cell.view C).has z) :
    (coin c.price • K.val ^ (8400:ℝ) • portrait C s r.ideal .rem z) ≈ₖ goal₀ z := by
  by_cases he : Ev (C = .print c.sender C.ep)
  · have hb : Ev (brushCell s C.ep = C) := by
      evt [he, h.ready.sender] with he hs
      rw [brushCell, hs]; exact he.symm
    have hbz : (Cell.view (brushCell s C.ep)).has z := by
      simp only [Cell.view, Cell.Near]; evrw [hb]; exact hz
    refine (((h.job r).portray hbz).smul (coin.modt c.price)).cong ?_ ?_
    · evt [boost_top, hb] with e b; rw [e, b]
    · evt [h.ready.tint, he] with e he
      rw [target, ite_eq_left he, deposit, e]; rfl
  · replace he := Ev.not_iff.mpr he
    have hl : Ev (C.leg ≠ none) := by
      evt [he, h.over.vertex] with he hv
      exact fun h => he (Cell.ext hv h rfl)
    have lab : Lab c s r.ideal C := ⟨h.job r, h.over⟩
    refine (((Like.zero (lab.portrait_leg _ hz hl)).smul
      (K.pow_mag 8400).bd.modt).smul (coin.modt c.price)).trans (.of_eq ?_)
    evt [he] with e
    rw [target, ite_eq_right e, smul_zero, smul_zero]; rfl

def paired [Cur] (c : Tint) (s : Spot) (C : Cell) (A : Setting) (J J' : Glyph) : CTenF :=
  clash C A.1 (stream c.sender s C.ep false J A) (stream c.sender s C.ep true J' A)

/-- Second rectangular difference: on the two fast inputs of the clash. -/
def box [Cur] (c : Tint) (s : Spot) (C : Cell) (A : Setting) : CTenF :=
  let g := paired c s C A
  (g (ink s false) (ink s true) - g (ink s false) 0) - (g 0 (ink s true) - g 0 0)

theorem paired_meter {J' : ℋ Glyph} (hj : Lit c s false J) (hj' : Lit c s true J') :
    Meter C c.sender c.x (fun A => paired c s C A J J') :=
  (h.load hj).clash_meter (h.load hj') h.over

theorem box_meter : Meter C c.sender c.x (box c s C) :=
  have hj := ink_lit h.ready false
  have hj' := ink_lit h.ready true
  ((h.paired_meter hj hj').sub (h.paired_meter hj .zero)).sub
    ((h.paired_meter .zero hj').sub (h.paired_meter .zero .zero))

/-- The rectangular valuation now pays for the target. -/
theorem box_match : Matches C (box c s C (r.atCap p)) goal₀ := by
  refine h.box_meter.paid r (h.target_cap r) (cell_bd.mpr fun z hz => ?_)
  refine (((h.twin r).evaluated h.over hz).add ((h.target_price r hz).negl _)).congr ?_
  evt [ink_eq h.ready false, ink_eq h.ready true] with i j
  rw [box, i, j]
  simp only [rect, trial, zero_smul]
  exact sub_add_sub_cancel ..

omit h [Post] in
theorem corners {w x y z t : ℋ CTenF} (hx : Matches C x 0) (hy : Matches C y 0)
    (hz : Matches C z 0) (h : Matches C ((w-x) - (y-z)) t) : Matches C w t :=
  .trans ((hx.add (hy.sub hz)).adjust (by evt []; abel)) h

theorem paired_match :
    Matches C (paired c s C (r.atCap p) (ink s false) (ink s true)) goal₀ := by
  have h00 := (h.axis false true).quiet.waive r
  have h10 := h.axis_match r (by decide : false ≠ true)
  have h01 : Matches C (paired c s C (r.atCap p) 0 (ink s true)) 0 :=
    .trans (.of_eq (.all (clash_comm ..))) (h.axis_match r (by decide : true ≠ false))
  exact corners h10 h01 h00 (h.box_match r)

theorem duet_load : Load C c.sender c.x (duet c.sender s C.ep) :=
  (h.load (ink_lit h.ready _)).add (h.load (ink_lit h.ready _))

/-- Single-spot estimate: up to our target order, the full response at
cap p is exactly this spot's deposit on the root cell, zero on a leg. -/
theorem rendered :
    Matches C (pool C (r.atCap p).1 (duet c.sender s C.ep (r.atCap p))) goal₀ := by
  have g b := (h.pure_solo b).one r h.ready
  have hz := ((Load.zero .bot).pool_meter h.over).waive r
  exact corners (g false) (g true) hz (h.paired_match r)

theorem duet_tubed (ha : Valid c.sender p A) : Tubed C s (duet c.sender s C.ep A) := by
  intro i _ j Y hn
  by_contra ho
  have g (b : Bool) : K.Negl (stream₀ b (ink s b) A i j Y) := by
    unfold stream strand
    by_cases he : Ev (i = (s.loom.beam b).gate)
    · refine (h.near (ink_lit h.ready b) ha (Y := Y)
        (fun hy => ho ⟨b, he, Scale.Bd.mono hy (by pay)⟩) j).congr ?_
      evt [he] with he; rw [he, Pi.single_eq_same]
    · refine Scale.Negl.zero.congr ?_
      evt [Ev.not_iff.mpr he] with he
      rw [Pi.single_eq_of_ne he]; rfl
  exact hn ((g false).add (g true))

end Shot

/-! ## Posting all the letters -/

/-- A blank card; the mask can issue at non-negligible strength. -/
def blank : Letter := ⟨fun _ => 0, 1⟩

/-- Assign a spot's postcard to a fibre. -/
def message [Cur] (i : Fibre) (s : Spot) : Letter :=
  if i = s.loom.beam false then postcard s false
  else if i = s.loom.beam true then postcard s true
  else blank

/-- The whole letter (blank plus all single-shot changes from blank). -/
def bundle [Cur] (T : Finset Spot) (i : Fibre) : Letter :=
  ⟨fun u => ∑ s ∈ T, (message i s).text u,
    1 + ∑ s ∈ T, ((message i s).mask - 1)⟩

def Hit (i : ℋ Fibre) (s : ℋ Spot) : Prop :=
  ∃ b : Bool, Ev (i = s.loom.beam b)

theorem message_hit (he : Ev (i = s.loom.beam b)) :
    Ev (message i s = postcard s b) := by
  evt [he] with he
  rw [he]
  cases b <;> simp [message, Ne.symm (Loom.beam_ne _)]

omit [Epoch] in
theorem miss (h : ¬ Hit i s) (b : Bool) : Ev (i ≠ s.loom.beam b) :=
  Ev.not_iff.mpr (fun hh => h ⟨_, hh⟩)

theorem message_miss (h : ¬ Hit i s) : Ev (message i s = blank) := by
  evt [miss h false, miss h true] with h₁ h₂
  rw [message, ite_eq_right h₁, ite_eq_right h₂]

theorem duet_miss (h : ¬ Hit i s) : Ev (duet k s n A i.gate = 0) := by
  evt [miss h false, miss h true] with h₁ h₂
  simp only [duet, stream, strand, Pi.add_apply, Pi.single_eq_of_ne (Fibre.gate_injective.ne h₁),
    Pi.single_eq_of_ne (Fibre.gate_injective.ne h₂), add_zero]

theorem duet_hit (he : Ev (i = s.loom.beam b)) :
    Ev (duet k s n A i.gate = drop k i n (message i s) A) := by
  evt [he, message_hit he, Shot.distinct (s := s) (by decide : false ≠ true)] with he hl hn
  rw [hl, he]
  cases b <;> simp only [duet, stream, strand, Pi.add_apply, Pi.single_eq_of_ne hn,
    Pi.single_eq_of_ne (Ne.symm hn), Pi.single_eq_same, add_zero, zero_add] <;> rfl

derive_ev LetterBand

omit [Epoch] in
theorem blank_band : LetterBand x blank := ⟨fun _ => .zero, unit_good⟩

variable {T : ℋ (Finset Spot)}

namespace Catalogue
variable [Post] (h : Catalogue T k)
include h

omit [Post] in
theorem picked (hs : Ev (s ∈ T)) : ∃ c, Spot.Ready c s ∧ c.sender = k := by
  obtain ⟨c, hc⟩ := h.spot hs
  exact ⟨c, hc, Ev.const_iff.mp (by evt [hc.sender, h.same hs] with a b; exact a.symm.trans b)⟩

theorem unit_band (hs : Ev (s ∈ T)) : LetterBand p (message i s) := by
  by_cases hi : Hit i s
  · obtain ⟨b, he⟩ := hi
    evrw [message_hit he]
    exact (ink_lit (h.spot hs).choose_spec b).label
  evrw [message_miss hi]; exact blank_band

theorem bulk_band : LetterBand p (bundle T i) :=
  ⟨fun u => (Token.Target.hsum h.card (fun _ hs => (h.unit_band hs).msg u)).mono le_rfl (by pay),
    unit_good.add ((Token.Target.hsum h.card
      (fun _ hs => (h.unit_band hs).mask.sub unit_good)).mono le_rfl (by pay))⟩

/-! ### Address decomposition

On this fibre at each address we can focus on just one spot.
We may take its single message as representing the whole bundle,
and blank as representing any other spot's message. For late,
"address" can be arbitrary but we must represent the letter exactly.
This lets us add up changes in readings from blank.
-/

/-- A shot which could affect this reading (regardless of address if late). -/
def Selected (k : Bool) (i : ℋ Fibre) (y : ℋ ℝ) (s : ℋ Spot) : Prop :=
  ∃ b : Bool, Ev (i = s.loom.beam b) ∧
    (k = false → K.Bd (-r/2) (spotY s b 0 - y))

variable {t : ℋ Spot} {u : ℋ ℝ}

omit h [Post] [Epoch] in
private theorem loom_unique {l l' : Loom} {b b' : Bool} (hk : l.sender = true)
    (he : l.beam b = l'.beam b') : l = l' := by
  cases l <;> cases hk
  cases l' <;> cases b' <;> cases he <;> rfl

theorem unique (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (is : Selected k i u s) (it : Selected k i u t) : Ev (s = t) := by
  obtain ⟨b, he, hd⟩ := is
  obtain ⟨b', he', hd'⟩ := it
  have ee : Ev (s.loom.beam b = t.loom.beam b') := by
    evt [he, he'] with e e'; exact e.symm.trans e'
  cases k
  · exact h.address hs ht b b' ee (((hd rfl).sub (hd' rfl)).congr
      (.all (sub_sub_sub_cancel_right ..)))
  · by_contra hn
    have neq := (h.valid.apart _ _ hs ht (Ev.not_iff.mpr hn)).dedicated
    apply Ev.const_iff.mp
    evt [h.same hs, ee, neq] with late he neq
    exact neq late (loom_unique late he)

/-- Peers at an address; requires all addresses if late (exact message then). -/
structure Peers (k : Bool) (u : ℋ ℝ) (L L' : ℋ Letter) : Prop extends Agree u L L' where
  late (_ : k = true) : Ev (L.text = L'.text)

omit h [Post] in
theorem Peers.of_eq {L L' : ℋ Letter} (he : Ev (L = L')) : Peers k u L L' where
  mask := he.mono (congrArg _)
  text _ _ _ := Scale.Negl.zero.congr (by evt [he] with he; rw [he, sub_self])
  late _ := he.mono (congrArg _)

theorem inert (ht : Ev (t ∈ T)) (hn : ¬ Selected k i u t) : Peers k u (message i t) blank := by
  by_cases miss : ¬ Hit i t
  · exact .of_eq (message_miss miss)
  obtain ⟨b, he⟩ := not_not.mp miss
  have hk : k = false := by_contra fun hh => hn ⟨b, he, fun e => (hh e).elim⟩
  subst k
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · evt [message_hit he, h.same ht] with hh hk
    rw [hh]
    exact ite_eq_right (by simp [hk])
  · intro v z hz
    have foot := (ink_lit (h.spot ht).choose_spec b).footprint v
    have far : ¬ K.Bd (-r) (z - spotY t b) := by
      intro near
      have coeff : K.Bd (-r) (z 0 - spotY t b 0) :=
        near.mono_left (Ev.all (norm_le_pi_norm (z - spotY t b) 0))
      exact hn ⟨b, he, fun _ => (hz.sub (coeff.mono (by pay))).congr
        (.all (sub_sub_sub_cancel_left ..))⟩
    refine (foot z far).congr ?_
    evt [message_hit he] with hh
    rw [hh]
    exact (sub_zero _).symm

theorem choose_focus (hne : Ev T.Nonempty) (i : ℋ Fibre) (u : ℋ ℝ) :
    ∃ s : ℋ Spot, Ev (s ∈ T) ∧
      ∀ t : ℋ Spot, Ev (t ∈ T) → Ev (s ≠ t) → Peers k u (message i t) blank := by
  by_cases hy : ∃ s : ℋ Spot, Ev (s ∈ T) ∧ Selected k i u s
  · obtain ⟨s, hs, hs'⟩ := hy
    exact ⟨s, hs, fun _ ht hn => h.inert ht fun ht' =>
      Ev.not_iff.mp hn (h.unique hs ht hs' ht')⟩
  obtain ⟨s, hs⟩ := Ev.exists_iff.mp hne
  exact ⟨s, hs, fun _ ht _ => h.inert ht fun ht' => hy ⟨_, ht, ht'⟩⟩

omit [Post] in
theorem focused (hs : Ev (s ∈ T))
    (g : ∀ t : ℋ Spot, Ev (t ∈ T) → Ev (s ≠ t) → Peers k u (message i t) blank) :
    Peers k u (bundle T i) (message i s) where
  mask := by
    have eqn : Ev (∀ t ∈ T, t ≠ s → (message i t).mask = 1) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
        Ev.imp_iff.mpr fun hn => (g _ ht (hn.mono Ne.symm)).mask
    evt [hs, eqn] with hs eqn
    simp only [bundle]
    rw [Finset.sum_eq_single_of_mem s hs]
    · abel
    · exact fun t ht hn => sub_eq_zero.mpr (eqn t ht hn)
  text v z hz := by
    simp only [bundle, Finset.sum_apply]
    exact Like.isolate h.card.modt hs (fun t => (message i t).text v z)
      (fun t ht hn => ((g t ht hn).text v z hz).congr (.all (sub_zero _)))
  late hk := by
    have eqn : Ev (∀ t ∈ T, t ≠ s → (message i t).text = blank.text) :=
      Ev.forall_iff.mpr fun _ => Ev.imp_iff.mpr fun ht =>
        Ev.imp_iff.mpr fun hn => (g _ ht (hn.mono Ne.symm)).late hk
    evt [hs, eqn] with hs eqn
    funext v
    exact Finset.sum_eq_single_of_mem s hs fun t ht hn => congrFun (eqn t ht hn) v

section
variable {E : Type} [SeminormedAddCommGroup E]

/-- On any reading that has an address (if early), additivity of
**changes from blank** on substituting the whole album's text. -/
theorem split_response (F : ℋ (Letter → E))
    (focus : k = false → ∃ u : ℋ ℝ, ∀ L L' : ℋ Letter,
      LetterBand p L → LetterBand p L' → Agree u L L' → F L ≈ₖ F L') :
    (F (bundle T i) - F blank) ≈ₖ ∑ s ∈ T, (F (message i s) - F blank) := by
  by_cases hempty : Ev (T = ∅)
  · refine Like.of_eq ?_
    evt [hempty]
    simp [hempty, bundle, blank]
  have hn : Ev T.Nonempty :=
    (Ev.not_iff.mpr hempty).mono Finset.nonempty_iff_ne_empty.mpr
  obtain ⟨u, go⟩ : ∃ u : ℋ ℝ, ∀ L L' : ℋ Letter,
      LetterBand p L → LetterBand p L' → Peers k u L L' → F L ≈ₖ F L' := by
    cases k
    · obtain ⟨u, f⟩ := focus rfl
      exact ⟨u, fun _ _ a b g => f _ _ a b g.toAgree⟩
    · refine ⟨0, fun L L' _ _ g => .of_eq ?_⟩
      evt [g.mask, g.late rfl] with hm ht
      exact congrArg F (congrArg₂ Letter.mk ht hm)
  obtain ⟨s, hs, g⟩ := h.choose_focus hn i u
  exact ((go _ _ h.bulk_band (h.unit_band hs) (h.focused hs g)).sub .refl).trans
    (Like.isolate h.card.modt hs (fun t => F (message i t) - F blank) (fun t ht hn =>
      go _ _ (h.unit_band ht) blank_band (g t ht hn))).symm

end

/-! ### Assemble by separation -/

theorem read_message (hs : Ev (s ∈ T)) (r : Route k) (hr : ReportLaw C k R) :
    Matches C (reading k R i n (message i s) (r.atCap p)) 0 := by
  by_cases hi : Hit i s
  · obtain ⟨c, hc, he⟩ := h.picked hs
    subst k
    obtain ⟨b, hb⟩ := hi
    refine Matches.trans (.of_eq ?_) (reading_postcard (i := i) (n := n) (b := b) hc r hr)
    evt [message_hit hb] with e; rw [e]
  refine Matches.trans (.of_eq ?_) ((reading_meter (i := i) (n := n) hr .bot blank_band).waive r)
  evt [message_miss hi] with e; rw [e]

/-- Whole-letter result at a gate. -/
theorem read_bundle (r : Route k) (hr : ReportLaw C k R) :
    Matches C (reading k R i n (bundle T i) (r.atCap p)) 0 := by
  let F : ℋ (Letter → CTenF) := fun L => reading k R i n L (r.atCap p)
  let diff : ℋ (Spot → CTenF) := fun s => F (message i s) - F blank
  have band {L : ℋ Letter} (hl : LetterBand p L) : (Cell.view C).Band 0 p (-fee k) (F L) :=
    hr.band (r.p.input_p hl)
  have h₀ : Matches C (F blank) 0 := (reading_meter hr .bot blank_band).waive r
  -- Add up single estimates on changes from blank.
  have hs := Matches.hsum (f := diff) (g := fun _ => 0 - 0) h.card
    (fun _ ht => (h.read_message ht r hr).sub h₀)
  simp only [sub_self, Finset.sum_const_zero] at hs
  suffices hl : Matches C (F (bundle T i) - F blank) (∑ s ∈ T, diff s) from
    ((hl.trans hs).add h₀).adjust (by evt []; rw [sub_add_cancel, add_zero])
  -- So need only add pointwise, thanks to common caps.
  have cap := (View.Band.hsum (a := diff) h.card
    fun _ ht => (band (h.unit_band ht)).sub (band blank_band)).cap
  simp only [Finset.sum_fn (α := X 4)]
  refine Matches.of_null (cell_null
    (((band h.bulk_band).sub (band blank_band)).cap.sub cap) (fun y hy => ?_))
  refine h.split_response (fun L => F L y) (fun hk => ?_)
  obtain ⟨u, hu⟩ := hr.address hk y hy
  exact ⟨u, fun _ _ a b => hu _ _ _ _ (r.p.input_p a) (r.p.input_p b)⟩

/-- At the print input: blank negligible; changes add. -/
theorem post_input (hi : Uses k i) (ha : Valid k p A) :
    K.TrSimilar (drop k i n (bundle T i) A) ((∑ s ∈ T, duet k s n A) i.gate) := by
  intro j Y
  simp only [Pi.sub_apply, Finset.sum_apply]
  let F : ℋ (Letter → ER.Ten ℂ) := fun L => drop k i n L A j Y
  have law := Kit.receipt hi n
  have z : F blank ≈ₖ 0 :=
    Like.zero (law.blank (ha.input_p blank_band) (.all rfl) j Y)
  have split := h.split_response (i := i) F (fun hk => ⟨_, fun _ _ a b g =>
    law.address hk (ha.input_p a) (ha.input_p b) Y g j⟩)
  have f0 (L : ℋ Letter) : (F L - F blank) ≈ₖ F L :=
    (Like.refl.sub z).cong (.all rfl) (.all (sub_zero _))
  refine ((f0 _).symm.trans split).trans (Like.hsum h.card.modt ?_)
  intro s _
  by_cases hs : Hit i s
  · obtain ⟨b, hb⟩ := hs
    refine (f0 _).trans (.of_eq ?_)
    evt [duet_hit (k := k) (A := A) (n := n) hb] with e
    rw [e]
  refine Like.of_eq ?_
  evt [duet_miss (k := k) (A := A) (n := n) hs, message_miss hs] with e g
  rw [e, g, sub_self]
  rfl

/-- Print result with whole letters: spatial separation. -/
theorem pool_bundle (hc : OverPrint C k) (r : Route k)
    {v : ℋ Feed} (hv : Disk C v)
    (ht : ∀ a : ℋ Addr, Ev (a ∈ C.root.inputs) → ∃ i : ℋ Fibre,
      Uses k i ∧ Ev (a = i.gate) ∧
      Ev (v a = drop k i C.ep (bundle T i) (r.atCap p))) :
    Matches C (pool C (r.atCap p).1 v) (∑ s ∈ T, Shot.target k C r.ideal s) := by
  let U : ℋ (Spot → Feed) := fun s => duet k s C.ep (r.atCap p)
  refine Matches.trans (Matches.of_null (separate h hc (r.p.beam (by pay)) U
    ⟨?_, hv, ?_⟩)) (Matches.hsum h.card ?_)
  · intro s hs
    obtain ⟨c, hc', rfl⟩ := h.picked hs
    have sh : Shot c s C := ⟨hc', hc⟩
    exact ⟨sh.duet_load.disk (r.p.mono (by pay)), sh.duet_tubed r.p⟩
  · intro a ha
    obtain ⟨i, hi, he, hv⟩ := ht a ha
    exact (h.post_input hi r.p).congr (hv.mono Eq.symm) (by evt [he] with e; rw [e])
  · intro s hs
    obtain ⟨c, hc', rfl⟩ := h.picked hs
    exact Shot.rendered ⟨hc', hc⟩ r

end Catalogue

/-! ## Full installation -/

/-- Finset of spots by sender. -/
def sheets (α : Album) (k : Bool) : Finset Spot :=
  tabs (α.filter fun s => s.loom.sender = k)

/-- Actual programmed letter table. -/
def dispatch [Cur] (α : Album) (i : Fibre) : Letter :=
  bundle (sheets α i.sender) i

variable {α : ℋ Album}

theorem filter_valid (h : Album.Valid α) (k : Bool) :
    Album.Valid (α.filter fun s => s.loom.sender = k) where
  card := h.card.mono_left (by
    evt []
    simp only [Real.norm_natCast, Nat.cast_le]
    exact Multiset.card_le_card (Multiset.filter_le _ _))
  nodup := h.nodup.mono (fun h => h.filter _)
  spot s hs := h.spot s (hs.mono (fun hs => (Multiset.mem_filter.mp hs).1))
  apart s t hs ht := h.apart s t (hs.mono (fun h => (Multiset.mem_filter.mp h).1))
    (ht.mono fun h => (Multiset.mem_filter.mp h).1)

theorem catalogue (h : Album.Valid α) (k : Bool) : Catalogue (sheets α k) k :=
  ⟨(filter_valid h k).congr ((tabs_val (filter_valid h k)).mono Eq.symm), by
    evt [tabs_val (filter_valid h k)] with e
    intro s hs
    have g := Multiset.mem_filter.mp (show s ∈ α.filter (fun s => s.loom.sender = k) from by
      rw [← e]; exact hs)
    exact g.2⟩

theorem sent (hi : Uses k i) :
    Ev (dispatch α i = bundle (sheets α k) i) := by
  evt [hi.sender] with e
  rw [dispatch, e]

theorem sent_band [Post] (h : Album.Valid α) (i : ℋ Fibre) (hi : Ev (i ∈ fibres)) :
    LetterBand flashTop (dispatch α i) := by
  obtain ⟨k, hk⟩ := Ev.exists_const i.sender
  evrw [sent (k := k) (α := α) ⟨hi, hk⟩]
  exact extend_band (catalogue h k).bulk_band top_p

theorem target_eq (h : Album.Valid α) (v : ℋ Low) :
    Ev (unC (∑ s ∈ sheets α k, Shot.target k C v s) = cellTarget α v k C) := by
  evt [tabs_val (filter_valid h k)] with e
  rw [cellTarget]
  split
  next he =>
    rw [← e, raster_tab]
    simp only [Shot.target, ite_eq_left he]; rfl
  next he =>
    simp only [Shot.target, ite_eq_right he, Finset.sum_const_zero]
    rfl

/-- Invert print-slot assignment. -/
def source : Addr → Fibre := Function.invFun Fibre.gate

theorem reply_to [Printers] (hc : OverPrint C k)
    {a : ℋ Addr} (ha : Ev (a ∈ C.root.inputs)) :
    Uses k (source a) ∧ Ev (a = (source a).gate) := by
  have g : Ev (source a ∈ fibres ∧ (source a).sender = k ∧ a = (source a).gate) := by
    evt [hc.vertex, ha, prints_iff] with e ha law
    rw [Cell.root, e] at ha
    change a ∈ board.slots (.print k) at ha
    rw [Board.slots] at ha
    classical
    obtain ⟨-, p, hp⟩ := Finset.mem_filter.mp ha
    obtain ⟨i, hi, hp, hk⟩ := (law _ _).mp hp
    have ea : a = i.gate := congrArg Port.gate hp
    rw [ea, source, Function.leftInverse_invFun Fibre.gate_injective i]
    exact ⟨hi, hk.symm, rfl⟩
  exact ⟨⟨g.mono fun a => a.1, g.mono fun a => a.2.1⟩, g.mono fun a => a.2.2⟩

variable [Post] {W w : ℋ Witness}

/-- Full-installation hypotheses frozen. -/
structure Office (α : ℋ Album) (W w : ℋ Witness) : Prop where
  valid : Album.Valid α
  stage : Staged (dispatch α) w
  ok : Cert layout W
  stores : Stores W senderLayout w

namespace Office
variable (h : Office α W w)
include h

theorem setup (ha : Valid k ceiling A) : SetUp w k ceiling W A.1 A.2 :=
  ha.setup ⟨le_rfl, by pay⟩ h.ok h.stores

/-- Gate case. -/
theorem gate (hc : Ev C.Ok) (hz : Ev (C.zone = .send k))
    (hg : Ev (∃ j, C.vertex = .gate j)) :
    Success α W C k := by
  obtain ⟨i, n, R, hi, hr, approx⟩ := h.stage.report _ hc k hz hg
  have ht := catalogue h.valid k
  refine ⟨reading k R i n (bundle (sheets α k) i), ⟨reading_meter hr .top ht.bulk_band, ?_, ?_⟩, ?_⟩
  · intro A ha
    refine ((approx _ _ _ (h.setup ha)).mono (by pay)).congr ?_
    evt [sent (α := α) hi] with e
    rw [e]; rfl
  · exact fun hx _ ha => h.stage.cap_gate (ha.setup hx h.ok h.stores) _ hc hz hg
  · intro r
    refine (ht.read_bundle r hr).real.trans (.of_eq ?_)
    evt [hg] with hg
    rw [cellTarget, ite_eq_right]
    · rfl
    · intro he
      rw [he] at hg
      obtain ⟨_, e⟩ := hg
      cases e

/-- The tree feed. -/
def mail [Cur] (α : Album) (C : Cell) (k : Bool) (A : Setting) : Feed :=
  fun a => drop k (source a) C.ep (bundle (sheets α k) (source a)) A

/-- The actual plant feed. -/
def physical [Cur] (W : Witness) (C : Cell) (k : Bool) (A : Setting) : Feed :=
  (plantRun W A.1 A.2).printInput k C.ep

local notation "predicted" => (mail α C k)
local notation "actual" => (physical W C k)

section
variable (hc : OverPrint C k)
include hc

omit h [Post] in
theorem exact_bill : Ev (bill W C A = unC (pool C A.1 (actual A))) := by
  evt [Run.journal_print (plantRun W A.1 A.2) hc.vertex] with eq
  rw [bill, Run.residue, eq]
  rfl

theorem load : Load C k p predicted where
  range := .top
  stock lo hi ha _ hh := (Kit.receipt (reply_to hc hh).1 _).safe
    (ha.input .top (catalogue h.valid k).bulk_band lo hi)
  plot hr _ hh := (Kit.receipt (reply_to hc hh).1 _).plot
    (hr.input .top (catalogue h.valid k).bulk_band)

theorem fed_physical (hx : x ∈ Set.Icc ceiling 0.051) (ha : Valid k x A)
    (hxy : max x (m+a) ≤ y) :
    Fed C.root.inputs y 30 (actual A) := by
  intro j hj
  obtain ⟨hi, e⟩ := reply_to hc hj
  refine ((h.stage.cap_print (ha.setup hx h.ok h.stores) hi C.ep).mono (by pay [hxy]) le_rfl).congr ?_
  evt [e] with e
  rw [← e]
  rfl

/-- Lane replacements through last print, by plot Lipschitz. -/
theorem compare (ha : Valid k ceiling A) :
    (Cell.view C).Bd (-(Ep.s/2)) (bill W C A - unC (pool C A.1 (predicted A))) := by
  have lip : (Cell.view C).Bd (-(Ep.s-30))
      (pool C A.1 (actual A) - pool C A.1 (predicted A)) := by
    refine pool_lip hc (ha.beam (by pay))
      (h.fed_physical hc ⟨le_rfl, by pay⟩ ha (by pay))
      ((h.load hc).disk ha) ?_ (by pay)
    intro j hj
    obtain ⟨hi, e⟩ := reply_to hc hj
    refine (h.stage.print (h.setup ha) hi C.ep).congr ?_
    evt [e, sent (α := α) hi] with e hg
    rw [← e, hg]
    rfl
  refine cell_bd.mpr fun y hy =>
    ((cell_bd.mp lip y hy).mono (by pay)).mono_left ?_
  evt [exact_bill (W := W) (A := A) hc] with he
  rw [he]
  exact unC_norm (pool C A.1 (actual A) - pool C A.1 (predicted A)) y

/-- Print case. -/
theorem deliver : Success α W C k := by
  refine ⟨_, ⟨(h.load hc).pool_meter hc, fun ha => h.compare hc ha, ?_⟩, ?_⟩
  · intro x hx A ha
    have bounds : e ≤ max x (m+a) ∧ max x (m+a) ≤ 0.051 :=
      ⟨le_max_of_le_right (by pay), max_le hx.right (by pay)⟩
    exact (unC_cap (pool_cap hc bounds
      (ha.mono (le_max_left ..)).lf' (h.fed_physical hc hx ha le_rfl))).congr
      ((exact_bill hc).mono Eq.symm)
  · intro r
    have hf := (h.load hc).disk (r.p.mono (by pay))
    refine ((catalogue h.valid k).pool_bundle hc r hf ?_).real.trans (.of_eq (target_eq h.valid _))
    intro a ha
    exact ⟨_, (reply_to hc ha).1, (reply_to hc ha).2, .all rfl⟩
end

theorem wins (hc : Ev C.Ok) (hz : Ev (C.zone = .send k)) :
    Success α W C k := by
  by_cases hg : Ev (∃ j, C.vertex = .gate j)
  · exact h.gate hc hz hg
  refine h.deliver ⟨hc, ?_⟩
  evt [hz, Ev.not_iff.mpr hg] with hz hn
  unfold Cell.zone at hz
  split at hz
  next g e => exact (hn ⟨_, e⟩).elim
  next b e => cases hz; exact e

end Office

public theorem programmable (α : ℋ Album) (h : Album.Valid α) :
    ∃ w, SenderProgram α w := by
  obtain ⟨w, hw⟩ := Kit.program _ (sent_band h)
  refine ⟨w, program_of_success α w hw.cert ?_⟩
  intro W ok hs k C hc hz
  have h' : Office α W w := ⟨h, hw, ok, hs⟩
  exact h'.wins hc hz

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Send

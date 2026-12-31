module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.ForgeSolver
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.PacketExpression.Restore

/-!
# Reading a Forge receipt

Use the Console context. The extra bits are
public inscription and (in late) the early bank. Signals are the analog
players. We tie the indexing to `MemoryGeometry.Deck`.

Read the receipt from gains etc.: use a **calibrated** Console
bill function; through-gains from the restorations; and some simple
"strokes" for computing copy weights. Transfer accuracy, privacy,
erasure and disk testing to the receipt.

Hence `Blueprint.press`: to make our Forge by calling the playlist
engine on an appropriate program, we "just" need to check the
feed formulas with these receipts, in exact script semantics.
See Programs for that (and cost checks).
-/

open OAI.Analysis.VectorCalculus OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Forge.Build
open ResponseSwitch (Phase sign sign_norm)
open MemoryGeometry LocalizedVorticity LocalizedVorticity.SDK Book PacketExpression
open scoped FastVector LocalizedVorticity.Finance

variable {d : MemoryGeometry.Dim}

section

/-! ### Slot tags -/

abbrev extraCell : (d : MemoryGeometry.Dim) → Phase → Type
  | d, .late => d.cell (.bank .early)
  | _, .early => Empty

abbrev inscription (d : MemoryGeometry.Dim) := d.Pocket .ord ⊕ d.Pocket .spec
abbrev split (d : MemoryGeometry.Dim) (p : Phase) :=
  (Unit ⊕ d.cell (.bank p)) ⊕ (inscription d ⊕ extraCell d p)

abbrev clerk : Crew.Clerk .late := ⟨.bank .early, by decide⟩

def other : {p : Phase} → extraCell d p → d.Command p
  | .late, i => ⟨clerk, i⟩
  | .early, i => Empty.elim i

def bankTo : (p q : Phase) → Crew.carries p (.bank q) →
    d.cell (.bank q) → split d p
  | .late, .late => fun _ i => .inl (.inr i)
  | .late, .early => fun _ i => .inr (.inr i)
  | .early, .early => fun _ i => .inl (.inr i)
  | .early, .late => fun h => False.elim h

def inverse {p} (i : d.Command p) : split d p := by
  rcases i with ⟨⟨c, h⟩, i⟩
  cases c
  case bank q => exact bankTo p q h.1 i
  case data =>
    cases i with
    | inl i => exact .inl (.inl i)
    | inr i => exact .inr (.inl i)
  all_goals exact False.elim h.2

/-- Split the commands into plus, bank, inscription, other bank
(the last only if at Minus). -/
def unsplit (d : MemoryGeometry.Dim) (p : Phase) : split d p ≃ d.Command p where
  toFun
    | .inl (.inl i) => ⟨.ofData p, .inl i⟩
    | .inl (.inr i) => ⟨.ofBank p, i⟩
    | .inr (.inl i) => ⟨.ofData p, .inr i⟩
    | .inr (.inr i) => other i
  invFun := inverse
  left_inv := by
    rintro ((i | i) | (i | i))
    · rfl
    · cases p <;> rfl
    · rfl
    · cases p; rfl; exact Empty.elim i
  right_inv := by
    rintro ⟨⟨c, a, h⟩, i⟩
    cases c
    case bank q =>
      cases p <;> cases q
      · rfl
      · rfl
      · exact False.elim a
      · rfl
    case data => cases i <;> rfl
    all_goals exact False.elim h

def merge (d : MemoryGeometry.Dim)
    (p : Phase) : (d.Command p ⊕ d.Note p) ≃ d.Cargo p where
  toFun := Sum.elim Dim.key Dim.wire
  invFun
    | ⟨⟨c, h⟩, i⟩ =>
      if b : c.Bit then .inl ⟨⟨c, h.1, b⟩, i⟩ else .inr ⟨⟨c, h.1, h.2, b⟩, i⟩
  left_inv := by
    rintro (⟨⟨c, a, b⟩, i⟩ | ⟨⟨c, a, h, b⟩, i⟩)
    · exact dite_eq_left b
    · exact dite_eq_right b
  right_inv := by
    rintro ⟨⟨c, a, h⟩, i⟩
    dsimp only
    split <;> rfl

variable (D : Deck d)

abbrev extraBook : (p : Phase) → Bundle (extraCell d p)
  | .late => D.bank .early
  | .early => .zero

variable (p : Phase)

abbrev commands : Bundle (d.Command p) :=
  ((Bundle.sum (.singleton .unit) (D.bank p)).sum
    (D.inscription.sum (extraBook D p))).relabel (unsplit d p)

abbrev notes : Bundle (d.Note p) :=
  .choice fun c : Crew.Player p => D.roll c

/-- Re-index the input bundles into a Console context.
Same books packed in a different order: see `rects`. -/
abbrev socket : Bundle (d.Cargo p) :=
  ((commands D p).sum (notes D p)).relabel (merge d p)

abbrev frame : ResponseSwitch.Frame d.toDim :=
  ⟨D.con, D.inscription.toFam.sum (extraBook D p).toFam, (notes D p).toFam⟩

abbrev ctx := (frame D p).ctx p
abbrev out := (D.outlet p).toFam
abbrev plus : (ctx D p).b.I := (frame D p).plus p
abbrev priv (b : d.Book p) : (ctx D p).b.I := (frame D p).priv p b

/-- Book boundaries stay within one reputation badge. -/
def tone : (ctx D p).b.I → Badge d
  | .inl (.inl _) => .plus
  | .inl (.inr b) => .sheet p b.sheet
  | .inr (.inl _) => .inscription
  | .inr (.inr b) => by
    cases p
    · exact .sheet .early b.sheet
    · exact Empty.elim b

theorem tone_spec (i : (ctx D p).b.I) (j) :
    keyBadge ((commands D p).atPage i j) = tone D p i := by
  rcases i with ((_ | _) | (_ | b))
  · rfl
  · rfl
  · rfl
  · cases p; rfl; exact Empty.elim b

variable {D p}

theorem rects {L : d.Cargo p → Place} (h : (D.cargo p).Rects L) :
    (socket D p).Rects L := by
  rintro (((j | b) | (j | b)) | ⟨c, b⟩)
  · exact h ⟨(Crew.Clerk.ofData p).worker, .inl j⟩
  · exact h ⟨(Crew.Clerk.ofBank p).worker, b⟩
  · exact h ⟨(Crew.Clerk.ofData p).worker, .inr j⟩
  · cases p
    · exact h ⟨clerk.worker, b⟩
    · exact Empty.elim b
  · exact h ⟨c.worker, b⟩

/-! ### Inputs -/

abbrev Cmd (d : MemoryGeometry.Dim) (p : Phase) := d.Command p → ℂ

/-- Read actual digital inputs in context order. -/
def pack (D : Deck d) (x : Cmd d p) :
    Value (ctx D p).b :=
  fun i j => x ((commands D p).atPage i j)

def signs (D : Deck d) (p : Phase) (s : Preset d) := pack D (s.issue p)

def listen (D : Deck d) (b : d.Cargo p → ℂ) :
    Value (ctx D p).s :=
  fun i j => b (Dim.wire ((notes D p).atPage i j))

variable {s : Preset d} {x y : Cmd d p}

theorem ports {b} (h : ∀ i, b (Dim.key i) = x i) :
    (ctx D p).ports (socket D p).slot (pack D x) (listen D b) = b :=
  Ctx.ports_eq_iff.mpr
    ⟨fun i j => (h ((commands D p).atPage i j)).symm, fun _ _ => rfl⟩

theorem shared {i} (h : Share x y (tone D p i)) : pack D x i = pack D y i :=
  funext (fun j => h _ (tone_spec D p i j))

theorem signed (D : Deck d) (p) (s) :
    Signed (signs D p s) := by
  intro i j
  unfold signs pack Preset.issue Preset.key sign
  split <;> simp

theorem tilt (h : s.Paid x) : Tilt (signs D p s) (pack D x) :=
  ⟨signed D p s, fun _ _ => (h _).trans (by norm_num)⟩

theorem latched (h : Ready x) : Latched (pack D x) :=
  let ⟨_, hx⟩ := h
  ⟨_, tilt hx⟩

end

variable {D : Deck d} {p : Phase}

abbrev V (D : Deck d)
    (p : Phase) := Voice (ctx D p) (out D p)
abbrev R (D : Deck d)
    (p : Phase) := Record (ctx D p) (out D p)
abbrev Readout (D : Deck d) (p : Phase) :=
  ResponseSwitch.Wind (frame D p) p → ResponseSwitch.Bill d.toDim p

/-! ### Observables -/

def terminal : {p : Phase} → d.Terminal p → d.Exit p
  | .late => Sum.inl
  | .early => Sum.inr

def perk : {p : Phase} → d.Perk p → d.Exit p
  | .late => Sum.inr
  | .early => Sum.inl

def post (v : V D p) := unroll (D.outlet p).slot v.post

def wind (v : V D p) : ResponseSwitch.Wind (frame D p) p :=
  ⟨v.vox, fun i => post v (terminal i)⟩

/-- Labels for the pre-post gain copy factors.
Blank: gain 1. Key: one of the restored bits. Spread: broadcast of plus. -/
inductive Stroke (d : MemoryGeometry.Dim) (p : Phase)
  | blank
  | key (i : d.Command p)
  | spread (i : d.Y)

def late : d.Tag → Stroke d .late
  | ⟨.bank q, i⟩ => .key ⟨⟨.bank q, trivial, trivial⟩, i⟩
  | ⟨.data, i⟩ => .key ⟨.ofData .late, i⟩
  | ⟨.mic, i⟩ => .spread i
  | ⟨.seed, _⟩ => .key ⟨.ofData .late, .inl ()⟩
  | _ => .blank

/-- Which kind of stroke each copy should use. -/
def mark : {p : Phase} → d.Perk p → Stroke d p
  | .late, i => late (Dim.cornTag i)
  | .early, i => .key ⟨.ofData .early, i⟩

def ink (v : V D p) : Stroke d p → ℂ
  | .blank => 1
  | .key i => unroll (commands D p).slot v.vox.bit i
  | .spread i =>
    v.vox.gbroad (B := D.con.Y) (fun _ => ()) (.bit (plus D p)) i *
      v.vox.bit (plus D p) ()

def copy (v : V D p) (i : d.Perk p) : ℂ :=
  post v (perk i) * ink v (mark i)

/-- Computing a receipt. Cord comes from restorations;
the rest just needs the final script voice. -/
def goods (Q : Readout D p) (r : R D p) : Goods d p :=
  ⟨Q (wind r.voice), unroll (notes D p).slot r.gain, copy r.voice⟩

def color : Stroke d p → Badge d
  | .key i => keyBadge i
  | _ => .plus

def digit (s : Preset d) : Stroke d p → Bool
  | .key i => s.bit (Dim.keyTag i)
  | _ => true

theorem mark_ok (i : d.Perk p) :
    color (mark i) = perkBadge i ∧ ∀ s, digit s (mark i) =
      s.bit (Dim.perkTag i) := by
  cases p
  · simp only [mark, perkBadge, Dim.perkTag]
    generalize Dim.cornTag i = t
    rcases t with ⟨c, j⟩
    cases c <;> exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩

variable {E : ℝ} {B : ResponseSwitch.Budget} {s : Preset d} {v : V D p} {Q : Readout D p}

/-! ### Privacy -/

def badgeOf : Bulletin (ctx D p) → Badge d
  | none => .plus
  | some i => tone D p i

theorem visible (D : Deck d) (x y : Cmd d p) :
    SameBits (Share x y ∘ badgeOf) (pack D x) (pack D y) :=
  fun _ => shared

def Covers (x y : Cmd d p) (r r' : R D p) :=
  Record.Same (Share x y ∘ badgeOf) r r'

namespace Covers
variable {x y : Cmd d p} {r r' : R D p}
  (h : Covers x y r r')
include h

theorem through : post r.voice = post
    r'.voice := congrArg (unroll _) h.post
theorem plus_bit (hp : Share x y .plus) :
    r.voice.vox.bit (plus D p) = r'.voice.vox.bit (plus D p) :=
  h.bit _ hp

theorem ink_eq {t} (hp : Share x y (color t)) : ink r.voice t = ink r'.voice t := by
  cases t
  case blank => rfl
  case key i =>
    obtain ⟨⟨b, j⟩, rfl⟩ := (commands D p).slot.surjective i
    change Share x y (keyBadge ((commands D p).atPage b j)) at hp
    rw [tone_spec] at hp
    simp only [ink, unroll_tag, h.bit b hp]
  case spread i =>
    rw [ink, ink, h.air, h.plus_bit hp]

theorem copy_eq (Q : Readout D p) (i) (hp : Share x y (perkBadge i)) :
    (goods Q r).copy i = (goods Q r').copy i := by
  rw [← (mark_ok i).1] at hp
  simp only [goods, copy, h.through, h.ink_eq hp]

theorem same (hp : Share x y .plus) :
    ResponseSwitch.Wind.Same (wind r.voice)
      (wind r'.voice) :=
  ⟨h.air, congrFun (h.plus_bit hp) _, funext (fun _ => congrFun h.through _)⟩

theorem twin (b : d.Book p) (hp : Share x y (.sheet p b.sheet)) :
    ResponseSwitch.Wind.Twin (wind r.voice)
      (wind r'.voice) b :=
  h.multi (priv D p b) hp

end Covers

/-! ### Accuracy -/

/-- Enough depth and accuracy for the two restorations. -/
structure Tuning (c : LocalizedVorticity.Caps) (E : ℝ) (B : ResponseSwitch.Budget)
    (d : MemoryGeometry.Dim) : Prop where
  scrub : Scrub c E d.K
  delta : E ^ (-0.012 : ℝ) ≤ B.δ
  small : B.ε ≤ 1 / 1000

def Sure (E : ℝ) (s : Preset d) (v : V D p) :=
  v.Clean E (signs D p s)

abbrev tol (E : ℝ) := E ^ (-0.012 : ℝ)

theorem post_close (h : Sure E s v) (i) : ‖post
    v i - 1‖ ≤ tolerance E := h.post _ _

theorem plus_close (h : Sure E s v) :
    ‖v.vox.bit (plus D p) () - 1‖ ≤ 3 * residue E :=
  have : signs D p s (plus D p) () = 1 := Complex.ofReal_one
  this ▸ h.bit (plus D p) ()

variable {c : LocalizedVorticity.Caps}

section
variable [c.Funds] (t : Tuning c E B d)
include t

theorem safe (h : Sure E s v) :
    (wind v).Safe B (s.bank p) := by
  have ht : tolerance E ≤ B.δ := by pay [t.delta, t.scrub.allows.1]
  have hr : 3 * residue E ≤ B.δ := by pay [t.delta, t.scrub.allows.1]
  refine ⟨?_, (plus_close h).trans hr, fun b j => (h.bit (priv D p b) j).trans hr,
    fun _ => (post_close h _).trans ht⟩
  exact ⟨⟨fun _ _ _ _ _ _ => (h.close.gmix ..).trans ht,
    fun _ _ _ => (h.close.gbroad ..).trans ht, fun _ _ _ => (h.close.gmean ..).trans ht⟩,
    fun _ _ _ => (h.close.multi ..).trans ht⟩

theorem ink_close (h : Sure E s v) (m : Stroke d p) :
    ‖ink v m - sign (digit s m)‖ ≤ E ^ (-0.0125 : ℝ) := by
  have he := t.scrub.allows.1
  cases m with
  | blank => simp [ink, digit, sign]; pay [he]
  | key i =>
    obtain ⟨⟨b, j⟩, rfl⟩ := (commands D p).slot.surjective i
    rw [ink, unroll_tag]
    exact (h.bit b j).trans (by pay [he])
  | spread i =>
    simp only [ink, digit]
    have e : (sign true : ℂ) = 1 := Complex.ofReal_one
    rw [e]
    exact (near_mul (h.close.gbroad ..) (plus_close h) (by pay [he])).trans (by pay [he])

theorem copy_close (h : Sure E s v) (i) :
    ‖copy v i - s.copy i‖ ≤ tol E := by
  have he := t.scrub.allows.1
  rw [copy, Preset.copy, ← (mark_ok i).2 s]
  apply (mul_err_left ..).trans
  have hp := post_close h (perk i)
  pay [hp, norm_close hp norm_one.le, he, ink_close t h (mark i), sign_norm (digit s (mark i))]

theorem trusted (q : ResponseSwitch.Calibrated B Q) {r : R D p}
    (h : r.Clean E (signs D p s)) : Trusted B E s (goods Q r) :=
  ⟨q.bounds (safe t h.voice),
    fun _ => (h.gain ..).trans (by pay [t.scrub.allows.1]), copy_close t h.voice⟩

end

/-! ### Disk tests; erasure -/

section

variable {m : Mode} {f : ℂ → V D p}

theorem test_wind (h : Voice.Tested m f) :
    ResponseSwitch.TestWind m (fun z => wind (f z)) :=
  ⟨h.vox, fun _ => h.post _ _⟩

theorem test_ink (h : Voice.Tested m f) (t) : Test m (fun z => ink (f z) t) := by
  cases t
  case blank => exact Test.one
  case key => exact h.vox.bit _ _
  case spread => exact (h.vox.gbroad ..).mul (h.vox.bit _ _)

theorem test_copy (h : Voice.Tested m f) (i) : Test m (fun z => copy (f z) i) :=
  (h.post _ _).mul (test_ink h _)

variable [c.Funds] (t : Tuning c E B d) (q : ResponseSwitch.Calibrated B Q)
include t q

theorem test_bill (h : Voice.Tested m f)
    (g : ∀ z ∈ disk, ∃ s, Sure E s (f z)) :
    ResponseSwitch.TestBill m (fun z => Q (wind (f z))) :=
  q.test (test_wind h) (fun z hz => let ⟨_, ok⟩ := g z hz; ⟨_, safe t ok⟩)

theorem test_goods {r : ℂ → R D p} (h : Record.Tested m r)
    (g : ∀ z ∈ disk, ∃ s, Sure E s (r z).voice) :
    TestGoods m (fun z => goods Q (r z)) :=
  ⟨test_bill t q h.voice g, fun _ => h.gain _ _, test_copy h.voice⟩

/-- Use a disk of accurate voices from DSL. The bill fields
inherit erasure without explicit conditioning estimates:
Schwarz on each observable, since the disk is tested and bounded. -/
theorem smudge {r r' : R D p}
    (blur : Blur E d.K (signs D p s) r.voice r'.voice) :
    Smudge (goods Q r) (goods Q r') (0.9 ^ d.K) := by
  obtain ⟨f, fx, fy, h, g⟩ := blur
  have test := test_bill t q h (fun z hz => ⟨s, g z hz⟩)
  have b z hz := q.bounds (safe t (g z hz))
  have diff {l : ℂ → ℂ} (hl : Test .hol l) (bl : ∀ z ∈ disk, ‖l z‖ ≤ c.V) :
      ‖l (spot d.K) - l 0‖ ≤ 0.9 ^ d.K :=
    (schwarz t.scrub.spot_mem hl bl).trans t.scrub.bound
  have v4 : 4 ≤ c.V := by pay []
  have vε : 1 + B.ε ≤ c.V := by linarith only [t.small, v4]
  constructor <;> dsimp only [goods] <;> rw [← fx, ← fy]
  · intro i
    have unit : ‖(s.copy i : ℂ)‖ ≤ 1 := (sign_norm _).le
    exact diff (test_copy h i) (fun z hz =>
      (norm_close (copy_close t (g z hz) i) unit).trans (by pay [t.scrub.allows.1]))
  · exact fun e j => diff (test.table e j) (fun z hz => ((b z hz).table e j).trans v4)
  · exact fun e j => diff (test.target e j) (fun z hz => ((b z hz).target e j).trans (by pay []))
  · exact fun i => diff (test.dr i) (fun z hz => (norm_close ((b z hz).dr i) norm_one.le).trans vε)
  · exact fun i => diff (test.dv i) (fun z hz => (norm_close ((b z hz).dv i) norm_one.le).trans vε)
  · exact fun i => diff (test.lit i) (fun z hz => ((b z hz).lit i).trans (by pay []))
  · exact fun i => diff (test.knob i) (fun z hz => ((b z hz).knob i).trans v4)

end

/-! ### Blueprint for the programs

This isolates the console-specific expression construction.
The playback equation applies to theoretical evaluations using
a given record and the receipts extracted from that record.
-/

abbrev Plan (D : Deck d) (p : Phase) := Prog (ctx D p) (out D p)

def replies (r : R D p) (P : Plan D p) (b : d.Cargo p → ℂ) :=
  unroll (D.outlet p).slot (r.voice.reply P (r.hear (listen D b)))

structure Blueprint (B : ResponseSwitch.Budget) (Q : Readout D p) (P : Plan D p) : Prop where
  calibrated : ResponseSwitch.Calibrated B Q
  parts i : ResponseSwitch.OutCost (f := frame D p) (p := p) B (P i)
  reply {r : R D p} {σ b a} : (wind r.voice).Safe B σ →
    Feeds B (goods Q r) b a → replies r P b = a

abbrev DeskType (D : Deck d) (p : Phase) :=
  ConsoleDesk (d.Cargo p) (d.Exit p) (ctx D p) (out D p)

def press (Q : Readout D p) (L : DeskType D p) : Solver d p :=
  L.map (pack D) (goods Q) badgeOf

variable [c.Funds] {L : DeskType D p} {P : Plan D p}

theorem Blueprint.press {inlet outlet A}
    (q : Blueprint B Q P) (t : Tuning c E B d)
    (h : Playlist c E inlet outlet (socket D p).slot (D.outlet p).slot
      d.K (start p) (mid p) (stop p) A P L) :
    Solves c E B inlet outlet A (press Q L) where
  toWarm := h.toWarm.map latched (fun hx _ _ => hx _) (by
    intro m v tv g
    apply test_goods t q.calibrated tv
    intro z hz
    obtain ⟨_, _, _, _, hp, ⟨s, hx⟩, eq⟩ := g z hz
    rw [eq]
    exact ⟨s, (h.clean hp (tilt hx)).voice⟩)
  paid := h.paid
  trusted hp hx := trusted t q.calibrated (h.clean hp (tilt hx))
  locality {e f v x y} _ _ _ := by
    obtain ⟨hc, emit⟩ := h.secure _ e f v (visible D x y)
    have cover : Covers x y _ _ := hc
    exact ⟨emit, congrArg (unroll _) hc.gain, cover.copy_eq Q,
      fun g => q.calibrated.same (cover.same g),
      fun g gs => q.calibrated.twin (cover.same g) (fun b => cover.twin b (gs _))⟩
  deck {e f v} hp s hs := by
    let x i := (s i).issue p
    let r i := (L.run e f (some v) (pack D (x i))).data
    have cover i j : Covers (x i) (x j) (r i) (r j) :=
      (h.secure _ e f v (visible D _ _)).1
    have ens : ResponseSwitch.Wind.Ensemble B (fun i => wind (r i).voice) := by
      refine ⟨?_, fun i j => (cover i j).same (Preset.share trivial), ?_⟩
      · intro i
        have good : Sure E (s i) (r i).voice := (h.clean hp (tilt ((s i).paid p))).voice
        have sf := safe t good
        rwa [hs] at sf
      · intro i j b g
        exact (cover i j).twin b (Preset.share (by dsimp only; rwa [hs, hs]))
    exact q.calibrated.deck ens
  erase hp hp' hx hy e := smudge t q.calibrated (h.erase hp hp' (tilt hx) (tilt hy) e)
  forget hp hp' hx hy := h.forget hp hp' (tilt hx) (tilt hy)
  shadow {e f x b a} hp hx hb hs feed := by
    have sh := h.shadow hp (latched hx) (s := listen D b) (fun _ _ => hs _)
    obtain ⟨s, ok⟩ := hx
    have reply := q.reply (safe t (h.clean hp (tilt ok)).voice) feed
    dsimp only at sh
    unfold replies at reply
    rwa [reply, ports hb] at sh

end StableCascade.Forge.Build

end

end OAI.MathematicalPhysics.NavierStokes

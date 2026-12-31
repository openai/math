module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Engine
public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Decode

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware

open Rev

variable {d : ℕ} {A : Alphabet d}

@[expose] public section

/-- Medium for ordinary tokens. -/
inductive Piece (A : Alphabet d)
  | idle
  | flip
  | pulse (p : Pulse d) (rev : Bool)
  | read (ax : Axis d) (bit : Fin (A.bands + 1))
  deriving Fintype, DecidableEq, Inhabited

abbrev Medium (A : Alphabet d) := Piece A ⊕ A.Label

abbrev Dispatch (A : Alphabet d) := Medium A × Bool

abbrev Triple := ℕ × ℕ × ℕ

/-- Three scaler settings and dispatch logic. -/
structure Panel (A : Alphabet d) where
  setting : Triple
  choice : Medium A
  target : Wire := .const false
  safe : Bool := true
  x : Wire := .const true
  y : Wire := .const true

def mask : Wire → ℕ
  | .const _ => 0
  | .bit i => 2 ^ i

namespace Panel

def enable (p : Panel A) (m : ℕ) := p.safe && p.x.read m && p.y.read m

def medium (p : Panel A) (m : ℕ) : Medium A :=
  bif p.enable m then p.choice else .inl .idle

def flag (p : Panel A) (m : ℕ) := p.target.read m

def dispatch (p : Panel A) (m : ℕ) : Dispatch A := (p.medium m, p.flag m)

def erase (p : Panel A) (m : ℕ) :=
  bif p.flag m then m ^^^ mask p.target else m

end Panel

/-! ## Programming the panel -/

-- `aspect` will be the binary exponent of the aspect factor of a full tape.
def pulseCount (f : Format) (aspect : ℕ) : Pulse d → ℕ
  | .move _ => 2 * f.shift
  | .mix .. => aspect
  | _ => 0

def bandBit (A : Alphabet d) (b : ℕ) : Fin (A.bands + 1) :=
  ⟨min b A.bands, Nat.lt_succ_of_le (min_le_right ..)⟩

def ordinary (A : Alphabet d) (f : Format) (aspect : ℕ) : Token d → Panel A
  | .skip => { setting := (0, 0, 0), choice := .inl .idle }
  | .gate g =>
    { setting := (0, 0, 0)
      choice := .inl .flip
      target := .bit g.target
      safe := g.x != .bit g.target && g.y != .bit g.target
      x := g.x
      y := g.y }
  | .pulse p r en =>
    { setting := (0, pulseCount f aspect p, pulseCount f aspect p)
      choice := .inl (.pulse p r)
      x := en }
  | .read ax mag b t en =>
    { setting := (0, mag, mag)
      choice := .inl (.read ax (bandBit A b))
      target := .bit t
      safe := en != .bit t
      x := en }

def gateSetting (aspect : ℕ) (g : Gateway A) : Triple :=
  (g.mag - aspect, g.mag - g.slide, g.slide)

def gateway (aspect : ℕ) (g : Gateway A) : Panel A where
  setting := gateSetting aspect g
  choice := .inr g.label
  target := if (A.slide g.label).isSome then .bit 1 else .const false

def panel (f : Format) (aspect : ℕ) : Op A → Panel A :=
  Sum.elim (ordinary A f aspect) (gateway aspect)

/-! ### What is required of a physical program -/

def Piece.toggle (c : Piece A) (wit : ℕ) : Bool :=
  match c with
  | .flip => true
  | .read _ b => wit.testBit b
  | _ => false

def Piece.act (c : Piece A) (f : Format) : Lift d ℂ :=
  match c with
  | .pulse p r => p.act f r
  | _ => 1

def Piece.Request (c : Piece A) (f : Format) (aspect j wit : ℕ) (z : Pairs d ℂ) : Prop :=
  match c with
  | .read ax _ => wit < A.bands ∧ ‖2 ^ j * z ax - wit‖ ≤ 1 / 4
  | .pulse p r =>
    j = pulseCount f aspect p ∧ p.Small f z ∧ p.Small f ((p.act f r).f z)
  | _ => True

/-- Compatibility for a successful run of an ordinary token. At both
ends, dispatch finds the same piece and the same erased memory. It thus
suffices for the physical program to use a tape built with this erased
memory, and with counts `(0, j, j)`, to implement the `act` and `toggle`
of the piece under `Request` (and ordinary buffer conditions).
-/
structure Matches (p : Panel A) (f : Format) (aspect : ℕ) (t : Token d)
    (m wit : ℕ) (z : Pairs d ℂ) (c : Piece A) (j : ℕ) : Prop where
  setting : p.setting = (0, j, j)
  pre : p.medium m = .inl c
  post : p.medium (t.next m wit) = .inl c
  flag : p.flag (t.next m wit) = (p.flag m ^^ c.toggle wit)
  erase : p.erase (t.next m wit) = p.erase m
  act : t.act f m = c.act f
  request : c.Request f aspect j wit z

theorem Panel.on {p : Panel A} {m} (h : p.enable m = true) : p.medium m = p.choice := by
  rw [medium, h]; rfl

theorem Panel.off {p : Panel A} {m} (h : p.enable m = false) :
    p.medium m = .inl .idle := by rw [medium, h]; rfl

theorem Panel.flag_toggle {p : Panel A} {i} (h : p.target = .bit i) (m b) :
    p.flag (toggle m i b) = (p.flag m ^^ b) := by
  simp [flag, h, Wire.read]

theorem Panel.erase_toggle {p : Panel A} {i} (h : p.target = .bit i) (m b) :
    p.erase (toggle m i b) = p.erase m := by
  rw [erase, erase, flag_toggle h, h, mask]
  change toggle (toggle m i b) i (p.flag m ^^ b) = toggle m i (p.flag m)
  cases b <;> cases p.flag m <;> first | rfl | exact toggle_toggle ..

private theorem inactive {p : Panel A} {f aspect t m wit z j}
    (s : p.setting = (0, j, j))
    (h : p.enable m = false)
    (e : Token.next t m wit = m)
    (k : t.act f m = 1) :
    Matches p f aspect t m wit z .idle j :=
  ⟨s, Panel.off h, by rw [e]; exact Panel.off h,
    by simp only [e, Piece.toggle, Bool.xor_false], by rw [e], k, trivial⟩

theorem ordinary_matches {t : Token d} {f : Format} {aspect m wit : ℕ} {z}
    (hb : f.bands = A.bands) (hs : 2 * f.shift ≤ f.width ^ 2) (ha : aspect ≤ f.width ^ 2)
    (hf : t.Fits f) (hv : t.Valid f m wit z) :
    ∃ j ≤ f.width ^ 2, ∃ c, Matches (ordinary A f aspect t) f aspect t m wit z c j := by
  cases t with
  | skip =>
    exact ⟨0, Nat.zero_le _, .idle, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  | gate g =>
    refine ⟨0, Nat.zero_le _, ?_⟩
    let P := ordinary A f aspect (.gate g)
    have ht : P.target = .bit g.target := rfl
    have hm (x) : P.enable x = g.ctrl x := rfl
    cases h : g.ctrl m
    · exact ⟨_, inactive rfl ((hm _).trans h) (by rw [Token.next, Gate.act, h]; rfl) rfl⟩
    · refine ⟨.flip, rfl, Panel.on ((hm _).trans h), ?_, ?_,
        Panel.erase_toggle ht m (g.ctrl m), rfl, trivial⟩
      · exact Panel.on ((hm _).trans ((Gate.ctrl_toggle ..).trans h))
      · rw [Token.next, Gate.act, h]
        exact Panel.flag_toggle ht m true
  | pulse p r en =>
    have hj : pulseCount f aspect p ≤ f.width ^ 2 := by
      cases p <;> first | exact hs | exact ha | exact Nat.zero_le _
    refine ⟨_, hj, ?_⟩
    have hm : (ordinary A f aspect (.pulse p r en)).enable m = en.read m := by
      simp [Panel.enable, ordinary, Wire.read]
    cases h : en.read m
    · exact ⟨_, inactive rfl (hm.trans h) rfl (by rw [Token.act, h]; rfl)⟩
    · have k : (Token.pulse p r en).act f m = p.act f r := by rw [Token.act, h]; rfl
      have hr := hv.extra h
      rw [k] at hr
      have hc := Panel.on (hm.trans h)
      exact ⟨.pulse p r, rfl, hc, hc, rfl, rfl, k, rfl, hr⟩
  | read ax j b t en =>
    refine ⟨j, hf.1, ?_⟩
    let P := ordinary A f aspect (.read ax j b t en)
    have ht : P.target = .bit t := rfl
    have hm (x) : P.enable x = Token.want en t x := Bool.and_true _
    cases h : Token.want en t m
    · exact ⟨_, inactive rfl ((hm _).trans h) (by rw [Token.next, h]; rfl) rfl⟩
    · refine ⟨.read ax (bandBit A b), rfl, Panel.on ((hm _).trans h), ?_, ?_, ?_, rfl,
        (hv.extra h).1.trans_eq hb, (hv.extra h).2⟩
      · rw [Token.next]
        exact Panel.on ((hm _).trans ((Token.want_toggle ..).trans h))
      · have e : (bandBit A b).val = b := min_eq_left (hf.2.1.trans_eq hb)
        rw [Token.next, h, Piece.toggle, e]
        exact Panel.flag_toggle ht m _
      · rw [Token.next]
        exact Panel.erase_toggle ht m _

def slideBit (l : A.Label) (m : ℕ) :=
  if (A.slide l).isSome then m.testBit 1 else false

theorem gateway_dispatch (aspect) (g : Gateway A) (m) :
    (gateway aspect g).dispatch m = (.inr g.label, slideBit (A := A) g.label m) := by
  refine Prod.ext rfl ?_
  simp only [gateway, Panel.dispatch, Panel.flag, slideBit]
  split <;> rfl

theorem gateway_erase (aspect) (g : Gateway A) (m) :
    (gateway aspect g).erase m = g.erase m := by
  simp only [gateway, Panel.erase, Panel.flag, Gateway.erase]
  split <;> rfl

/-! ## Packet and tapes -/

inductive Knob
  | first
  | middle
  | last

instance : Fintype Knob where
  elems := ⟨[Knob.first, .middle, .last], by simp⟩
  complete a := by cases a <;> simp

def Knob.count (s : Triple) : Knob → ℕ
  | .first => s.1
  | .middle => s.2.1
  | .last => s.2.2

inductive Socket
  | x
  | y
  | target

instance : Fintype Socket where
  elems := ⟨[Socket.x, .y, .target], by simp⟩
  complete a := by cases a <;> simp

def Panel.wire (p : Panel A) : Socket → Wire
  | .x => p.x
  | .y => p.y
  | .target => p.target

inductive Field (A : Alphabet d)
  | setting (i : Knob)
  | choice (c : Medium A)
  | safe
  | mask (s : Socket)
  | bypass (s : Socket)
  deriving Fintype

/-- Packet fields. Use one-hot bit masks for regular lookup; for a constant
wire use a zero mask and store the constant in the bypass field. -/
def Panel.data (p : Panel A) : Field A → ℕ
  | .setting i => i.count p.setting
  | .choice c => (decide (p.choice = c)).toNat
  | .safe => p.safe.toNat
  | .mask s => mask (p.wire s)
  | .bypass s => ((p.wire s).read 0).toNat

def Panel.packet (p : Panel A) (w : ℕ) (i : Field A) :=
  BitVec.ofNat w (p.data i)

open Decode Dig Source

abbrev Header (w : ℕ) :=
  (Pair w × Pair w) × ((Bool × BitVec w) × BitVec w)

def boot (b : Boot) : Pair b.width × Pair b.width :=
  ((BitVec.ofNat _ b.n, BitVec.ofNat _ b.width),
   (BitVec.ofNat _ b.data, BitVec.ofNat _ b.prog))

def clock (c : Clock) (w) := (c.lane, BitVec.ofNat w c.idx)

def header (b : Boot) (c : Clock) (m : ℕ) : Header b.width :=
  (boot b, clock c b.width, BitVec.ofNat _ m)

abbrev counter := (Track.rep Bool).prod Track.bits

abbrev mainTrack : Track Header :=
  let pair := Track.bits.prod Track.bits
  (pair.prod pair).prod (counter.prod Track.bits)

abbrev packetTrack (A : Alphabet d) := Track.bits.arr (Field A)
abbrev stageTrack (A : Alphabet d) := mainTrack.prod (packetTrack A)

/-- Canonical header cells. -/
def head (k : ℕ) (b : Boot) (c : Clock) (m : ℕ) : Fin b.width → Ink k :=
  ink k ∘ mainTrack.cells (header b c m)

/-- Canonical staging cells (memory argument: already erased). -/
def stage (k : ℕ) (b : Boot) (c : Clock) (p : Panel A) (m : ℕ) : Fin b.width → Ink k :=
  ink k ∘ (stageTrack A).cells (header b c m, p.packet b.width)

/-! ## Specification -/

def number (A : Alphabet d) := Fintype.equivFin (Field A)

def slot (i : Field A) : ℕ := number A i

/-- Machine produces bits of the packet. -/
def Decodes (M : NC.Machine) (b : Boot) (c : Clock) (p : Panel A) : Prop :=
  ∀ i j, j < b.width →
    M.Halts (NC.code (b, c)).testBit b.width Set.univ
      (M.init b.n (slot i * b.width + j) b.prog) ((p.data i).testBit j)

abbrev Glyph (k) := Cell (Ink k)

/-- Time for a decoding (also for a return). -/
def work (A : Alphabet d) (M : NC.Machine) (w : ℕ) :=
  span w + Decode.time M (Field A) w + span w

/-- Time for a scaler program (one-way). -/
def hum := Dial.bits.time

structure Kit (A : Alphabet d) (M : NC.Machine) (k : ℕ) where
  launch : Program (Glyph k) Unit (Dispatch A)
  finish : Program (Glyph k) (Dispatch A) Unit
  wait : Program (Glyph k) Unit Unit
  scaler : Knob → Program (Glyph k) Unit Unit

structure Ready (M : NC.Machine) (b : Boot) (c : Clock) (p : Panel A) (m : ℕ) : Prop where
  pos : 0 < b.width
  boot : b.Fits
  idx : c.idx < 2 ^ b.width
  mem : m.size ≤ b.width
  decode : Decodes M b c p

namespace Kit

variable {M : NC.Machine} {k : ℕ} (P : Kit A M k)

/-- Supplies scaler programs, exact on counts fitting the width. -/
structure Stock {w} (u : Fin w → Ink k) (s : Triple) : Prop where
  wait : Pass P.wait () (word u, []) () (word u, []) (work A M w) 0
  scaler (i : Knob) : i.count s < 2 ^ w →
    Pass (P.scaler i) () (word u, []) () (word u, []) (hum w) (i.count s)

structure Service (b : Boot) (c : Clock) (p : Panel A) (m : ℕ) : Prop where
  launch : Pass P.launch () (word (head k b c m), [])
    (p.dispatch m) (word (stage k b c p (p.erase m)), []) (work A M b.width) 0
  finish : Pass P.finish (p.dispatch m) (word (stage k b c p (p.erase m)), [])
    () (word (head k b (c.next b.width m) m), []) (work A M b.width) 0
  stock : P.Stock (stage k b c p (p.erase m)) p.setting

def Spec : Prop := ∀ ⦃b c p m⦄, Ready M b c p m → P.Service b c p m

end Kit

end -- public

open Decode Dig Source

/-! ## The decoder environment -/

private def nbit (b : Bool) (w) := BitVec.ofNat w b.toNat

private def env (w) (h : Header w) : Env w where
  n := h.1.1.1.toNat
  prog := h.1.2.2.toNat
  width := h.1.1.2.toNat
  proj := fork
    (fork (leaf h.1.1.1) (fork (leaf h.1.1.2) (fork (leaf h.1.2.1) (leaf h.1.2.2))))
    (fork (leaf (nbit h.2.1.1 w)) (leaf h.2.1.2))

private theorem reg_env {α I X : Type} {w : α → ℕ} {u : Source w I X}
    {q} (h : u.Has mainTrack q) : Reg u (fun x => env _ (q x)) := by
  have hl : u.Has .bits (fun x => nbit (q x).2.1.1 (w x)) :=
    Has.switch (y := fun x b => nbit b (w x)) h.snd.fst.fst.scalar (fun _ => .ofNat _)
  have hn := h.fst.fst.fst
  have hw := h.fst.fst.snd
  have hp := h.fst.snd.snd
  refine ⟨hn.congr (fun _ => (clip_id _).symm), hp.congr (fun _ => (clip_id _).symm),
    hw.congr (fun _ => (clip_id _).symm), ?_⟩
  exact RegProj.fork (.fork (.leaf hn) (.fork (.leaf hw)
    (.fork (.leaf h.fst.snd.fst) (.leaf hp)))) (.fork (.leaf hl) (.leaf h.snd.fst.snd))

private theorem bit_clip {i w} (hi : i < w) (m : ℕ) :
    (BitVec.ofNat w m).getLsbD i = m.testBit i := by
  rw [BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]

private theorem bit_lt {w : ℕ} (hw : 0 < w) (b : Bool) : b.toNat < 2 ^ w := by
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide) hw)
  cases b <;> decide

variable {M : NC.Machine}

private theorem leaf_ok {n w} (h : n < 2 ^ w) : Access (leaf (BitVec.ofNat w n)) n := by
  have e := Access.leaf (BitVec.ofNat w n)
  rw [toNat_clip h] at e
  exact e

private theorem Ready.correct {b c} {p : Panel A} {m} (h : Ready M b c p m) :
    Correct M slot (env _ (header b c m)) (p.packet b.width) := by
  have hn := Nat.size_le.mp h.boot.1
  have hw : b.width < 2 ^ b.width := Nat.lt_two_pow_self
  have hd := Nat.size_le.mp h.boot.2.1
  have hp := Nat.size_le.mp h.boot.2.2
  refine ⟨toNat_clip hw, NC.code (b, c), ?_, ?_⟩
  · exact Access.fork
      (.fork (leaf_ok hn) (.fork (leaf_ok hw) (.fork (leaf_ok hd) (leaf_ok hp))))
      (.fork (leaf_ok (bit_lt h.pos c.lane)) (leaf_ok h.idx))
  · intro i j hj
    simp only [env, header, Firmware.boot, Panel.packet, toNat_clip hn, toNat_clip hp, bit_clip hj]
    exact h.decode i j hj

/-! ## Regularity of dispatch -/

private theorem hit (m i : ℕ) : m &&& 2 ^ i = 0 ↔ m.testBit i = false := by
  constructor
  · intro h
    have e := congrArg (fun n => Nat.testBit n i) h
    simpa [Nat.testBit_two_pow] using e
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases he : i = j
    · subst j; simp [h]
    · simp [he]

private theorem read_ok {m k : ℕ} (hm : m < 2 ^ k) (a : Wire) :
    (!(decide (BitVec.ofNat k m &&& BitVec.ofNat k (mask a) = 0)) || a.read 0) =
      a.read m := by
  have hb : m &&& mask a < 2 ^ k := Nat.lt_of_le_of_lt Nat.and_le_left hm
  apply Bool.eq_iff_iff.mpr
  rw [← BitVec.ofNat_and]
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    BitVec.toNat_eq, toNat_clip hb]
  cases a <;> simp [Wire.read, mask, hit]

section

variable {α I X : Type} {w : α → ℕ} {u : Source w I X}

private abbrev Word (u : Source w I X) (n : α → ℕ) :=
  u.Has .bits (fun x => BitVec.ofNat _ (n x))

private theorem boolean {b : α → Bool} (h : Word u (fun x => (b x).toNat)) : u.Scalar b :=
  h.low.congr (fun x => (bit_clip (u.pos x) (b x).toNat).trans (by cases b x <;> rfl))

private theorem change_word {n j : α → ℕ} {b : α → Bool}
    (hn : Word u n) (hj : Word u j) (hb : u.Scalar b) :
    Word u (fun x => bif b x then n x ^^^ j x else n x) := by
  refine (Has.cond hb (hn.xor hj) hn).congr (fun x => ?_)
  dsimp only
  cases b x
  · rfl
  · exact BitVec.ofNat_xor.symm

private theorem one_hot {B : Type} [Finite B] [Nonempty B] [DecidableEq B]
    {f : α → B} (h : ∀ i, u.Scalar (fun x => decide (f x = i))) :
    u.Scalar f := by
  let g := fun b i : B => decide (b = i)
  have hh : u.Scalar (g ∘ f) := Scalar.pi h
  have hg : Function.Injective g := by
    intro a b he
    simpa [g] using congrFun he b
  exact (hh.map (Function.invFun g)).congr (fun _ => Function.leftInverse_invFun hg _)

private abbrev HasPanel (u : Source w I X) (p : α → Panel A) :=
  u.Has (packetTrack A) (fun x => (p x).packet _)

variable {p : α → Panel A} (hp : HasPanel u p) {m : α → ℕ}
include hp

private theorem has_target : Word u (fun x => mask (p x).target) :=
  hp.get (.mask .target)

private theorem has_dispatch (hm : Word u m) (hs : ∀ x, m x < 2 ^ w x) :
    u.Scalar (fun x => (p x).dispatch (m x)) := by
  have read (s) : u.Scalar (fun x => ((p x).wire s).read (m x)) := by
    have b : u.Scalar (fun x => ((p x).wire s).read 0) :=
      boolean (hp.get (.bypass s))
    exact (((hm.and (hp.get (.mask s))).eq .zero).map₂ b (fun a z => !a || z)).congr
      (fun x => read_ok (hs x) _)
  have safe : u.Scalar (fun x => (p x).safe) := boolean (hp.get .safe)
  have choice : u.Scalar (fun x => (p x).choice) :=
    one_hot (fun i => boolean (hp.get (.choice i)))
  have en := (safe.map₂ (read .x) Bool.and).map₂ (read .y) Bool.and
  exact (en.map₂ choice (fun b c => bif b then c else .inl .idle)).pair (read .target)

private theorem has_erase (hm : Word u m)
    (hf : u.Scalar (fun x => (p x).flag (m x))) :
    Word u (fun x => (p x).erase (m x)) :=
  change_word hm (has_target hp) hf

private theorem has_unerase (hf : u.Scalar (fun x => (p x).flag (m x)))
    (h : Word u (fun x => (p x).erase (m x))) :
    Word u m := by
  refine (change_word h (has_target hp) hf).congr (fun x => ?_)
  dsimp only [Panel.erase]
  cases (p x).flag (m x)
  · rfl
  · simp [Nat.xor_assoc]

end

/-! ## Clock -/

section

private def hatch {w} (j : BitVec w) (m : ℕ) :=
  decide (j = 0) && m.testBit 0

private theorem next_clock {w} {c : Clock} (hc : c.idx < 2 ^ w) (m : ℕ) :
    (clock (c.next w m) w).2 = (clock c w).2 + 1 ∧
    (clock (c.next w m) w).1 =
      ((clock c w).1 ^^ hatch (clock (c.next w m) w).2 m) := by
  have e : (clock c w).2 + 1 = BitVec.ofNat w (c.idx + 1) :=
    (BitVec.ofNat_add ..).symm
  rw [e]
  unfold Clock.next
  split
  next h =>
    rw [h]
    simp [clock, hatch, BitVec.toNat_eq, BitVec.toNat_ofNat]
  next h =>
    have hn : BitVec.ofNat w (c.idx + 1) ≠ 0 := by
      rw [Ne, BitVec.toNat_eq, toNat_clip (Nat.lt_of_le_of_ne hc h)]
      exact Nat.succ_ne_zero _
    refine ⟨rfl, ?_⟩
    dsimp only [clock, hatch]
    rw [decide_eq_false hn, Bool.false_and, Bool.xor_false]

variable {α I X : Type} {w : α → ℕ} {u : Source w I X}
  {c : α → Clock} {m : α → ℕ}

private theorem has_hatch {j} (hj : u.Has .bits j) (hm : Word u m) :
    u.Scalar (fun x => hatch (j x) (m x)) :=
  (hj.eq .zero).map₂ (hm.low.congr (fun x => bit_clip (u.pos x) (m x))) Bool.and

private theorem has_clock (hc : ∀ x, (c x).idx < 2 ^ w x) (hm : Word u m) :
    u.Has counter (fun x => clock (c x) _) ↔
    u.Has counter (fun x => clock ((c x).next (w x) (m x)) _) := by
  have he (x) := next_clock (hc x) (m x)
  constructor
  · intro h
    have hj := (h.snd.add .one).congr (fun x => (he x).1.symm)
    have hl := (h.fst.scalar.map₂ (has_hatch hj hm) Bool.xor).congr (fun x => (he x).2.symm)
    exact hl.has.pair hj
  · intro h
    have hj : u.Has .bits (fun x => (clock (c x) (w x)).2) := by
      refine (h.snd.sub .one).congr (fun x => ?_)
      rw [(he x).1, BitVec.add_sub_cancel]
    have hl : u.Scalar (fun x => (clock (c x) (w x)).1) := by
      refine (h.fst.scalar.map₂ (has_hatch h.snd hm) Bool.xor).congr (fun x => ?_)
      rw [(he x).2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    exact hl.has.pair hj

end

/-! ## Kit assembly -/

private structure Call (A : Alphabet d) (M : NC.Machine) where
  b : Boot
  c : Clock
  p : Panel A
  m : ℕ
  ready : Ready M b c p m

namespace Call

private abbrev width (x : Call A M) := x.b.width
private theorem pos (x : Call A M) : 0 < width x := x.ready.pos
private theorem idx (x : Call A M) : x.c.idx < 2 ^ width x := x.ready.idx

private abbrev start (x : Call A M) := header x.b x.c x.m
private abbrev done (x : Call A M) := header x.b (x.c.next x.width x.m) x.m

private abbrev pkt (x : Call A M) := x.p.packet x.width

private abbrev staged (x : Call A M) :=
  (header x.b x.c (x.p.erase x.m), x.pkt)

variable (A M)

private abbrev initial :=
  mainTrack.box (α := Call A M) pos start

private abbrev final :=
  mainTrack.box (α := Call A M) pos done

private abbrev middle :=
  (stageTrack A).box (α := Call A M) pos (fun x => (x.start, x.pkt))

private abbrev station :=
  (stageTrack A).box (α := Call A M) pos staged

private def control : Source (width (A := A) (M := M)) (Dispatch A) (stageTrack A).Cell :=
  ⟨fun x => x.p.dispatch x.m, (station A M).cells, pos⟩

private theorem advance : (initial A M).Can (final A M) span := by
  have h : (initial A M).Has mainTrack start := (initial A M).cells_vec
  have k : (final A M).Has mainTrack done := (final A M).cells_vec
  have hc := (has_clock idx (m := m) h.snd.snd).mp h.snd.fst
  have kc := (has_clock idx (m := m) k.snd.snd).mpr k.snd.fst
  exact box_regular (h.fst.pair (hc.pair h.snd.snd)) (k.fst.pair (kc.pair k.snd.snd))

private theorem decode :
    (initial A M).Can (middle A M) (Decode.time M (Field A)) :=
  can_decode M mainTrack env reg_env slot pos start pkt (fun x => x.ready.correct)

private theorem dispatch : (middle A M).Can (control A M) span := by
  let u := middle A M
  let v := control A M
  have h : u.Has (stageTrack A) (fun x => (x.start, x.pkt)) := u.cells_vec
  have k : v.Has (stageTrack A) staged := v.cells_vec
  have hd := has_dispatch (p := p) h.snd (m := m) h.fst.snd.snd
    (fun x => Nat.size_le.mp x.ready.mem)
  have he := has_erase (p := p) h.snd (m := m) h.fst.snd.snd (hd.map Prod.snd)
  have km := has_unerase (p := p) k.snd (m := m) (v.tag_scalar.map Prod.snd) k.fst.snd.snd
  exact can_regular hd ((h.fst.fst.pair (h.fst.snd.fst.pair he)).pair h.snd).vec
    (Scalar.const ()) ((k.fst.fst.pair (k.fst.snd.fst.pair km)).pair k.snd).vec

private theorem launch : (initial A M).Can (control A M) (work A M) :=
  ((initial A M).can_skip.seq (decode A M)).seq (dispatch A M)

private theorem finish : (control A M).Can (final A M) (work A M) :=
  ((dispatch A M).reverse.seq (decode A M).reverse).seq (advance A M)

private theorem wait : (station A M).Can (station A M) (work A M) :=
  let g := (station A M).can_skip
  (g.seq (can_delay M (Field A) (stageTrack A) pos staged)).seq g

private theorem scaler (i : Knob) :
    (station A M).Can (station A M) hum
      (fun x => (x.staged.2 (.setting i)).toNat) :=
  Track.can_tick (t := stageTrack A) (read := fun _ z => z.2 (.setting i))
    (by intro _ _ _ _ _ _ h; exact h.snd.get _) pos staged

end Call

open Filter

public theorem exists_kit (A : Alphabet d) (M : NC.Machine) :
    ∀ᶠ k in atTop, ∃ P : Kit A M k, P.Spec := by
  have s := Call.scaler A M
  unfold Can at s
  filter_upwards [Call.launch A M, Call.finish A M, Call.wait A M, eventually_all.mpr s]
    with k hk fk wk sk
  obtain ⟨l, hl⟩ := hk
  obtain ⟨f, hf⟩ := fk
  obtain ⟨w, hw⟩ := wk
  choose g hg using sk
  refine ⟨⟨l, f, w, g⟩, ?_⟩
  intro b c p m h
  let x : Call A M := ⟨b, c, p, m, h⟩
  refine ⟨hl x, hf x, hw x, fun i hi => ?_⟩
  rw [← toNat_clip hi]
  exact hg i x

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Firmware

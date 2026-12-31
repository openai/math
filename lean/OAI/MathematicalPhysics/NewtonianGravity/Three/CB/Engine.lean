module

public import OAI.MathematicalPhysics.NewtonianGravity.Rev.Circuit
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Code
public import OAI.MathematicalPhysics.NewtonianGravity.Two.KickBasic

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CB

/-!
## Header tokens

A token is a short description of one reversible elementary operation. It acts on:

* `mem`, a field of `width` bits (low order bits of a natural number);
* the tablet position and lifted-action accumulator (complexification of the
  "unplaced" coordinates in W units).

`Token.Fits` checks the instruction parameters (e.g. bit addresses) against
the format, not depending on the data.
`Token.Valid` checks geometric conditions (e.g. which band the exposed axis is in).
To execute a token with given `mem` (fitting the width), one needs `Fits` and `Valid`;
the resulting memory is given by `Token.next`, the lifted action by `Token.act`.

Later files prove a fixed finite list of through instructions can implement these
tokens with a fixed duration common to all tokens, with prediction of prefixes.
We use only a small menu of pulses here; synthesis of dyadic coefficients is at
the next layer.
-/

section

open Rev

/-- Width of the header tracks, exponent giving the working buffer,
and number of bands (centered at consecutive nonnegative integers). -/
structure Format where
  width : ℕ
  shift : ℕ
  bands : ℕ
  deriving Inhabited, DecidableEq

/-- Working buffer. -/
def Format.eps (f : Format) : ℝ := (2 ^ f.shift)⁻¹

/-- Unit of translation pulse. -/
def Format.unit (f : Format) : ℝ := (2 ^ (2 * f.shift))⁻¹

variable {d : ℕ}

/-- Elementary analog operations. -/
inductive Pulse (d : ℕ)
  | turn (i : Fin d)
  | double (i : Fin d)
  | square (i : Fin d)
  | cubic (i : Fin d)
  | move (i : Fin d)
  | mix (i j : Fin d)
  deriving Fintype, DecidableEq

def twoU : ℂˣ := Units.mk0 2 (NeZero.ne _)

def Pulse.pos (p : Pulse d) (f : Format) : Lift d ℂ :=
  match p with
  | .turn i => Lift.linear (Sp.turn i)
  | .double i => Lift.linear (Sp.squeeze i twoU)
  | .square i => (Shape.quad (.inl i)).lift 1
  | .cubic i => (Shape.cubic (.inl i)).lift 1
  | .move i => (Shape.lin (.inr i)).lift f.unit
  | .mix i j => (Shape.mix (.inr i) (.inr j)).lift 1

def Pulse.act (p : Pulse d) (f : Format) (rev : Bool) : Lift d ℂ :=
  bif rev then (p.pos f)⁻¹ else p.pos f

/-- For a move both initial and final positions must be small on the move axis. -/
def Pulse.Small (p : Pulse d) (f : Format) (z : Pairs d ℂ) : Prop :=
  match p with
  | .move i => ‖z (.inl i)‖ ≤ 100 * f.unit
  | _ => True

inductive Token (d : ℕ)
  | skip
  | gate (g : Gate)
  | pulse (p : Pulse d) (rev : Bool) (en : Wire)
  | read (ax : Axis d) (mag bit target : ℕ) (en : Wire)
  deriving Inhabited, DecidableEq

namespace Token

def Fits (t : Token d) (f : Format) : Prop :=
  match t with
  | .skip => True
  | .gate g => g.Fits f.width
  | .pulse _ _ en => en.Fits f.width
  | .read _ mag bit target en =>
      mag ≤ f.width ^ 2 ∧ bit ≤ f.bands ∧ target < f.width ∧ en.Fits f.width

def rev : Token d → Token d
  | .skip => .skip
  | .gate g => .gate g
  | .pulse p r en => .pulse p (!r) en
  | .read x m b y en => .read x m b y en

/-- Enable a read. As with gates, alias of target with control disables. -/
def want (en : Wire) (target mem : ℕ) : Bool :=
  en != .bit target && en.read mem

/-- Update of header memory.
For an enabled read, toggle the target by the indicated bit of the witness
(which must be the exposed band number). Otherwise `wit` is ignored. -/
def next (t : Token d) (mem wit : ℕ) : ℕ :=
  match t with
  | .gate g => g.act mem
  | .read _ _ bit target en =>
      toggle mem target (want en target mem && wit.testBit bit)
  | .pulse .. | .skip => mem

/-- Lifted tablet action (not including any through-slot bias). -/
def act (t : Token d) (f : Format) (mem : ℕ) : Lift d ℂ :=
  match t with
  | .pulse p r en => bif en.read mem then p.act f r else 1
  | .read .. | .gate .. | .skip => 1

def Extra (t : Token d) (f : Format) (mem wit : ℕ) (z : Pairs d ℂ) : Prop :=
  match t with
  | .pulse p _ en => en.read mem → p.Small f z ∧ p.Small f ((t.act f mem).f z)
  | .read ax mag _ target en =>
      want en target mem → wit < f.bands ∧ ‖2 ^ mag * z ax - wit‖ ≤ 1 / 4
  | .gate .. | .skip => True

/-- Geometry checks; in addition to `Fits` and the memory width check. -/
structure Valid (t : Token d) (f : Format) (mem wit : ℕ) (z : Pairs d ℂ) : Prop where
  small : ‖z‖ ≤ f.eps
  small_out : ‖(t.act f mem).f z‖ ≤ f.eps
  extra : t.Extra f mem wit z

end Token

/-! ### Binary encodings -/

def Format.tuple (f : Format) : ℕ × ℕ × ℕ :=
  (f.width, f.shift, f.bands)

instance : NC.Encode Format := .via Format.tuple

instance : NC.Encode (Pulse d) := .finite

def Token.tuple :
    Token d → Unit ⊕ Gate ⊕ (Pulse d × Bool × Wire) ⊕ (Axis d × ℕ × ℕ × ℕ × Wire)
  | .skip => .inl ()
  | .gate g => .inr (.inl g)
  | .pulse p r en => .inr (.inr (.inl (p, r, en)))
  | .read ax m b t en => .inr (.inr (.inr (ax, m, b, t, en)))

theorem Token.tuple_injective : Function.Injective (@Token.tuple d) := by
  intro a b h; cases a <;> cases b <;> cases h <;> rfl

instance : NC.Encode (Token d) := .via Token.tuple Token.tuple_injective

/-! ### Elementary laws -/

namespace Token

variable (t : Token d) (f : Format) (mem wit : ℕ)

private theorem toggle_size {s w i : ℕ} {b : Bool} (hs : s.size ≤ w) (hi : i < w) :
    (toggle s i b).size ≤ w := by
  cases b
  · exact hs
  · refine Nat.size_le.mpr (Nat.xor_lt_two_pow (Nat.size_le.mp hs) (Nat.size_le.mp ?_))
    exact Nat.size_pow.trans_le hi

theorem Fits.size_next {t : Token d} {f : Format} {mem : ℕ}
    (h : t.Fits f) (hm : mem.size ≤ f.width) (wit : ℕ) :
    (t.next mem wit).size ≤ f.width := by
  cases t with
  | skip | pulse => exact hm
  | read => exact toggle_size hm h.2.2.1
  | gate => exact toggle_size hm h.1

@[simp] theorem rev_rev : t.rev.rev = t := by
  cases t with
  | skip | gate | read => rfl
  | pulse _ r => cases r <;> rfl

@[simp] theorem fits_rev : t.rev.Fits f ↔ t.Fits f := by cases t <;> rfl

theorem want_toggle (en : Wire) (i s : ℕ) (b : Bool) :
    want en i (toggle s i b) = want en i s := by
  by_cases h : en = .bit i
  · simp [want, h]
  · rw [want, want, Wire.read_toggle h]

@[simp] theorem next_rev_next : t.rev.next (t.next mem wit) wit = mem := by
  cases t with
  | gate => exact Gate.act_act ..
  | read => rw [rev, next, next, want_toggle, toggle_toggle]
  | pulse | skip => rfl

@[simp] theorem act_rev_next : t.rev.act f (t.next mem wit) = (t.act f mem)⁻¹ := by
  cases t with
  | pulse p r en =>
    rw [rev, act, next, act]
    cases en.read mem
    · exact inv_one.symm
    cases r
    · rfl
    · exact (inv_inv ..).symm
  | skip | gate | read => exact inv_one.symm

theorem Valid.rev {t : Token d} {f : Format} {mem wit : ℕ} {z : Pairs d ℂ}
    (h : t.Valid f mem wit z) :
    t.rev.Valid f (t.next mem wit) wit ((t.act f mem).f z) := by
  have e : (t.rev.act f (t.next mem wit)).f ((t.act f mem).f z) = z := by
    rw [act_rev_next]
    exact Equiv.left_inv ..
  refine ⟨h.small_out, e.symm ▸ h.small, ?_⟩
  cases t with
  | skip | gate => trivial
  | read ax m b i en =>
    rw [Token.rev, Extra, next, want_toggle]
    exact h.extra
  | pulse p r en =>
    intro hr
    rw [e]
    exact ⟨(h.extra hr).2, (h.extra hr).1⟩

end Token

end

variable {d : ℕ}

def qvec (v : Fin d → ℝ) : Pairs d ℂ
  | .inl i => v i
  | .inr _ => 0

/-- Lifted position translation. -/
def qtrans (v : Fin d → ℝ) : Lift d ℂ := Lift.translate (qvec v)

/-- Powers of two on the positions, reciprocals on momenta. -/
def diag (j : Fin d → ℤ) : Lift d ℂ := Lift.linear (Sp.scale (fun i => twoU ^ j i))

/-- Placement: raise momenta by the specified binary exponents,
and add a position translation. -/
def place (v : Fin d → ℝ) (j : Fin d → ℕ) : Lift d ℂ :=
  qtrans v * diag (fun i => -(j i : ℤ))

inductive Kickable : Lift d ℂ → Prop where
  | one : Kickable 1
  | mul {a b} : Kickable a → Kickable b → Kickable (a * b)
  | inv {a} : Kickable a → Kickable a⁻¹
  | qtrans (v) (h : ∀ i, Two.IsDyad (v i)) : Kickable (qtrans v)
  | diag (j) : Kickable (diag j)
  | turn (i) : Kickable (Lift.linear (Sp.turn i))
  | square (i) : Kickable ((Shape.quad (.inl i)).lift 1)
  | cubic (i) : Kickable ((Shape.cubic (.inl i)).lift 1)
  | mix (i j) (h : i ≠ j) : Kickable ((Shape.mix (.inr i) (.inr j)).lift 1)

/-- A nominal through instruction; no common bias included. -/
structure Slot (d : ℕ) where
  dom : Set (Pairs d ℂ)
  act : Lift d ℂ

def Slot.image (s : Slot d) : Set (Pairs d ℂ) := s.act.f '' s.dom

structure Slot.Valid (s : Slot d) : Prop where
  compact : IsCompact s.dom
  convex : Convex ℝ s.dom
  real : ∃ z ∈ s.dom, ∀ x, (z x).im = 0
  kick : Kickable s.act

/-- Installation-independent parameters, including number of exposure bands
and specification of each port. -/
structure Alphabet (d : ℕ) where
  bands : ℕ
  count : ℕ
  /-- Departure rather than arrival -/
  out : Fin count → Bool
  /-- Pair for optional bit-dependent position displacement -/
  slide : Fin count → Option (Fin d)

abbrev Alphabet.Label (A : Alphabet d) := Fin A.count

/-- Fixed finite list of instructions. Each port is a unit box whose designated
origin is given by integral positions and zero momenta. At an outgoing port,
we leave room to *start* an additional route in that box. At an incoming port
we leave room to *end* one there. -/
structure Score (A : Alphabet d) where
  size : ℕ
  slot : Fin size → Slot d
  port : A.Label → Fin d → ℕ

namespace Score

variable {A : Alphabet d} (S : Score A)

abbrev Tag := Fin S.size

def origin (l : A.Label) : Fin d → ℝ := fun i => S.port l i

def hole (l : A.Label) : Set (Pairs d ℂ) :=
  Metric.closedBall (qvec (S.origin l)) 1

structure Valid : Prop where
  slots : ∀ i, (S.slot i).Valid
  dom : Pairwise fun i j => Disjoint (S.slot i).dom (S.slot j).dom
  image : Pairwise fun i j => Disjoint (S.slot i).image (S.slot j).image
  holes : Pairwise fun l m => Disjoint (S.hole l) (S.hole m)
  depart : ∀ l, A.out l → ∀ i, Disjoint (S.hole l) (S.slot i).dom
  arrive : ∀ l, A.out l = false → ∀ i, Disjoint (S.hole l) (S.slot i).image

end Score

/-! ## Engine specification -/

variable {A : Alphabet d}

/-- Boot record including immutable header data. Fields are binary words.
The NC instance size is `n`. -/
structure Boot where
  n : ℕ
  width : ℕ
  data : ℕ
  prog : ℕ
  deriving Inhabited, DecidableEq

def Boot.Fits (b : Boot) : Prop :=
  b.n.size ≤ b.width ∧ b.data.size ≤ b.width ∧ b.prog.size ≤ b.width

structure Clock where
  lane : Bool
  idx : ℕ
  deriving Inhabited, DecidableEq

/-- Advance using the hatch bit of *final* memory. -/
def Clock.next (c : Clock) (w mem : ℕ) : Clock :=
  if c.idx + 1 = 2 ^ w then ⟨c.lane ^^ mem.testBit 0, 0⟩ else ⟨c.lane, c.idx + 1⟩

/-- Passage between a tablet state and a port. Momentum magnification `2^mag`.
On a port with slide option: one extra position displacement `2^(-slide)`
controlled by memory bit 1. -/
structure Gateway (A : Alphabet d) where
  label : A.Label
  mag : ℕ
  slide : ℕ
  deriving DecidableEq

def Gateway.Fits (g : Gateway A) (f : Format) : Prop :=
  f.shift ≤ g.mag ∧ g.mag ≤ f.width ^ 2 ∧ 4 ≤ g.slide ∧ g.slide ≤ g.mag

/-- The tablet state is given on the non-port side. -/
structure Gateway.Valid (g : Gateway A) (f : Format) (z : Pairs d ℂ) : Prop where
  small : ‖z‖ ≤ f.eps
  momentum (i) : 2 ^ g.mag * ‖z (.inr i)‖ ≤ 1 / 64

/-- Erase the displacement bit if used. -/
def Gateway.erase (g : Gateway A) (mem : ℕ) : ℕ :=
  if (A.slide g.label).isSome then Rev.toggle mem 1 (mem.testBit 1) else mem

def Gateway.shift (g : Gateway A) (mem : ℕ) (i : Fin d) : ℝ :=
  if A.slide g.label = some i ∧ mem.testBit 1 then (2 ^ g.slide)⁻¹ else 0

/-- One programmable instruction. -/
abbrev Op (A : Alphabet d) := Token d ⊕ Gateway A

def Op.Fits : Op A → Format → Prop
  | .inl t => t.Fits
  | .inr g => g.Fits

/-- Data for a step, including a band witness when needed. For an arrival,
the step begins in the port with the specified memory packed into the state;
no match with a departure step is required (port state depends on all fields
in principle, except irrelevant witness). -/
structure Step (A : Alphabet d) where
  boot : Boot
  clock : Clock
  op : Op A
  mem : ℕ
  wit : ℕ
  deriving DecidableEq

abbrev Step.w (s : Step A) : ℕ := s.boot.width

def Op.Valid : Op A → Format → ℕ → ℕ → Pairs d ℂ → Prop
  | .inl t => t.Valid
  | .inr g => fun f _ _ => g.Valid f

section
open NC

def Boot.tuple (b : Boot) := (b.n, b.width, b.data, b.prog)
def Clock.tuple (c : Clock) := (c.lane, c.idx)
def Gateway.tuple (g : Gateway A) := (g.label, g.mag, g.slide)
def Step.tuple (s : Step A) := (s.boot, s.clock, s.op, s.mem, s.wit)

instance : Encode Boot := .via Boot.tuple

instance : Encode Clock := .via Clock.tuple

instance : Encode (Gateway A) := .via Gateway.tuple

instance : Encode (Step A) := .via Step.tuple

end

/-- Fixed engine. Its score and constants are fixed **before** any program or
ROM, before later accuracy and slot installation choices. -/
structure Engine (A : Alphabet d) where
  score : Score A
  /-- rate and duration bound constant -/
  K : ℕ
  /-- prefix bounds constant -/
  C : ℝ
  /-- giving buffer exponent `a * w` -/
  a : ℕ
  /-- minimum work width -/
  min : ℕ
  /-- token duration in slots -/
  time : ℕ → ℕ
  /-- placement momentum exponents per unit width -/
  ecc : Fin d → ℕ
  center : Boot → Clock → ℕ → Fin d → ℝ
  /-- position contribution at port of packed tape (argument: erased memory) -/
  pad : Boot → Clock → Gateway A → ℕ → Fin d → ℝ
  /-- ROM decodes to this instruction -/
  Decodes : Boot → Clock → Op A → Prop
  /-- tag of each slot to be executed -/
  tag : Step A → ℕ → score.Tag
  /-- prefix formula (from the stated tablet, even for arrival) -/
  loc : Step A → ℕ → Lift d ℂ

namespace Engine

variable (E : Engine A)

def fmt (w : ℕ) : Format := ⟨w, E.a * w, A.bands⟩

def head (b : Boot) (c : Clock) (mem : ℕ) : Lift d ℂ :=
  place (E.center b c mem) (fun i => E.ecc i * b.width)

/-- Offset from port origin. -/
def portOffset (b : Boot) (c : Clock) (g : Gateway A) (mem : ℕ) : Fin d → ℝ :=
  E.pad b c g (g.erase mem) + g.shift mem

def port (b : Boot) (c : Clock) (g : Gateway A) (mem : ℕ) : Lift d ℂ :=
  place (E.score.origin g.label + E.portOffset b c g mem) (fun _ => g.mag)

def src (s : Step A) : Lift d ℂ :=
  match s.op with
  | .inl _ => E.head s.boot s.clock s.mem
  | .inr g =>
      bif A.out g.label
      then E.head s.boot s.clock s.mem
      else E.port s.boot s.clock g s.mem

def dst (s : Step A) : Lift d ℂ :=
  match s.op with
  | .inl t =>
      let m := t.next s.mem s.wit
      E.head s.boot (s.clock.next s.w m) m * t.act (E.fmt s.w) s.mem
  | .inr g =>
      bif A.out g.label
      then E.port s.boot s.clock g s.mem
      else E.head s.boot (s.clock.next s.w s.mem) s.mem

def slot (s : Step A) (i : ℕ) : Slot d :=
  E.score.slot (E.tag s i)

/-- Soundness hypotheses. -/
structure OK (s : Step A) : Prop where
  large : E.min ≤ s.w
  boot : s.boot.Fits
  idx : s.clock.idx < 2 ^ s.w
  mem : s.mem.size ≤ s.w
  fits : s.op.Fits (E.fmt s.w)
  decode : E.Decodes s.boot s.clock s.op

def On (s : Step A) (z : Pairs d ℂ) : Prop :=
  s.op.Valid (E.fmt s.w) s.mem s.wit z

structure Run (s : Step A) (z : Pairs d ℂ) : Prop where
  start : E.loc s 0 = E.src s
  stop : E.loc s (E.time s.w) = E.dst s
  step : ∀ i, i < E.time s.w → E.loc s (i + 1) = (E.slot s i).act * E.loc s i
  mem : ∀ i, i < E.time s.w → (E.loc s i).f z ∈ (E.slot s i).dom
  bound : ∀ i, i ≤ E.time s.w → ‖(E.loc s i).f z‖ ≤ E.C
  shift : ∀ i, i ≤ E.time s.w → ‖(E.loc s i).k z‖ ≤ E.time s.w * E.C
  osc : ∀ i, i ≤ E.time s.w → ∀ z', E.On s z' →
    ‖(E.loc s i).k z - (E.loc s i).k z'‖ ≤ E.C

/-- Exact (not just asymptotic) part of the contract. -/
structure Valid : Prop where
  score : E.score.Valid
  a : 2 ≤ E.a
  min : 2 ≤ E.min
  ecc (i) : E.ecc i ≤ E.a
  time_pos (w : ℕ) : E.min ≤ w → 0 < E.time w
  time_le (w : ℕ) : E.min ≤ w → E.time w ≤ 2 ^ (E.K * w)
  center (b c m) : ‖E.center b c m‖ ≤ E.C
  pad (b c g m) : ‖E.pad b c g m‖ ≤ (2 ^ b.width)⁻¹
  center_bits (b c m i) : Two.DyadAt (E.K * b.width) (E.center b c m i)
  pad_bits (b c g m i) : Two.DyadAt (E.K * b.width) (E.pad b c g m i)
  run (s z) : E.OK s → E.On s z → E.Run s z

open NC Filter

/-- Specialize the engine (set `.prog`).

Apply with `boot` also depending on a *variable* program number, e.g. all numbers
fitting the width. Eventually, on instances where that number equals the fixed value returned
here, the schedule executes correctly (on valid data, by `run`).
The schedule can thus read its own ROM including the actual program number. -/
def Specializes : Prop :=
  ∀ {α : Type} (C : Ctx α) (b : α → Boot) (c : α → Clock) (op : α → Op A),
    Tendsto C.n C.l atTop →
    (∀ᶠ i in C.l, (b i).n = C.n i ∧ C.inp i = code (b i, c i)) →
    C.Poly (fun i => (b i).width) →
    (∃ ν : ℝ, 0 < ν ∧ ∀ᶠ i in C.l, ν * C.n i ≤ ((b i).width : ℝ)) →
    Runs .nc C op →
    ∃ p : ℕ, ∀ᶠ i in C.l, (b i).prog = p → E.Decodes (b i) (c i) (op i)

/-- Full header specification, including prediction.

`runs_loc` also applies away from the validity hypotheses of `run` (using
some arbitrary fallback values); claimed slot semantics are of course only
on valid data. If `width` has rate ν, prefix prediction has rate cost at most
`K * ν` in addition to the rate for accessing the data. -/
structure Spec : Prop extends E.Valid where
  /-- The packing stores boot data (even just the pad at a given port). -/
  pad_data {b b' : Boot} (hb : b.Fits) (hb' : b'.Fits)
      (hpos : 0 < b.width) (hlen : b.width ≤ b'.width)
      {c c'} {g g' : Gateway A} {m m'} (hg : g.label = g'.label)
      (h : 2 ^ (E.a * b.width) * ‖E.pad b c g m - E.pad b' c' g' m'‖ < 1 / 2) : b = b'
  specializes : E.Specializes
  runs_time {α : Type} {m : Mode} {C : Ctx α} {w : α → ℕ} :
    Runs m C w → C.Poly w → Runs m C (fun i => E.time (w i))
  runs_center {α : Type} {m : Mode} {C : Ctx α} {b c x} :
    Runs m C b → Runs m C c → Runs m C x → C.Poly (fun i => (b i).width) →
    RunsR m C (fun i => E.center (b i) (c i) (x i))
  runs_pad {α : Type} {m : Mode} {C : Ctx α} {b c g x} :
    Runs m C b → Runs m C c → Runs m C g → Runs m C x → C.Poly (fun i => (b i).width) →
    RunsR m C (fun i => E.pad (b i) (c i) (g i) (x i))
  runs_loc {α : Type} {C : Ctx α} {s : α → Step A} {j : α → ℕ} {r ν : ℝ} :
    0 ≤ r → 0 ≤ ν → Runs (.rate r) C s → Runs (.rate r) C j →
    RateBound C.l C.n ν (fun i => (s i).w) →
    Runs (.rate (r + E.K * ν)) C (fun i => E.tag (s i) (j i)) ∧
    RunsLift (.rate (r + E.K * ν)) C (fun i => E.loc (s i) (j i))

end Engine

def Contract : Prop :=
  ∀ {d}, 2 ≤ d → ∀ A : Alphabet d, ∃ E : Engine A, E.Spec

/-! ## Working with engines -/

/-! ### Placements -/

section
variable (v : Fin d → ℝ) (j : Fin d → ℤ) (n : Fin d → ℕ) (z : Pairs d ℂ) (i : Fin d)

@[simp] theorem qvec_inl : qvec v (.inl i) = v i := rfl
@[simp] theorem qvec_inr : qvec v (.inr i) = 0 := rfl
@[simp] theorem qvec_zero : qvec (d := d) 0 = 0 := by funext a; cases a <;> simp
@[simp] theorem qvec_add (u : Fin d → ℝ) : qvec (u + v) = qvec u + qvec v := by
  funext a; cases a <;> simp
@[simp] theorem qvec_neg : qvec (-v) = -qvec v := by funext a; cases a <;> simp

@[simp] theorem qtrans_f : (qtrans v).f z = z + qvec v := rfl

@[simp] theorem twoU_val : (twoU : ℂ) = 2 := rfl

@[simp] theorem diag_f_q :
    (diag j).f z (.inl i) = 2 ^ j i * z (.inl i) := by
  rw [diag, Lift.f_linear, Sp.scale_apply, Axis.factor, Units.val_zpow_eq_zpow_val, twoU_val]

@[simp] theorem diag_f_p :
    (diag j).f z (.inr i) = (2 ^ j i)⁻¹ * z (.inr i) := by
  simp [diag, Axis.factor]

@[simp] theorem place_f_q :
    (place v n).f z (.inl i) = (2 ^ n i)⁻¹ * z (.inl i) + v i := by
  simp [place]

@[simp] theorem place_f_p :
    (place v n).f z (.inr i) = 2 ^ n i * z (.inr i) := by
  simp [place]

@[simp] theorem pq_qvec : Pairs.pq (qvec v) z = 0 := by
  simp only [Pairs.pq_apply, qvec_inr, zero_mul, Finset.sum_const_zero]

@[simp] theorem cot_qtrans : (qtrans v).cot z = 0 := by
  simp [qtrans, Lift.cot_translate]

@[simp] theorem diag_k : (diag j).k z = 0 := rfl

@[simp] theorem pq_diag (w : Pairs d ℂ) :
    Pairs.pq ((diag j).f z) ((diag j).f w) = Pairs.pq z w := by
  rw [Pairs.pq_apply, Pairs.pq_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_f_p, diag_f_q, mul_mul_mul_comm,
    inv_mul_cancel₀ (zpow_ne_zero _ (NeZero.ne _)), one_mul]

@[simp] theorem cot_diag : (diag j).cot z = 0 := by
  rw [Lift.cot, diag_k, pq_diag, sub_self, smul_zero, add_zero]

@[simp] theorem cot_place : (place v n).cot z = 0 := by
  rw [place, Lift.cot_mul, cot_qtrans, cot_diag, add_zero]

theorem kickable_place (h : ∀ i, Two.IsDyad (v i)) : Kickable (place v n) :=
  .mul (.qtrans v h) (.diag _)

end

section
variable (v u : Fin d → ℝ) (j k : Fin d → ℤ)

@[simp] theorem qtrans_zero : qtrans (d := d) 0 = 1 := by simp [qtrans]

theorem qtrans_add : qtrans (v + u) = qtrans v * qtrans u := by
  unfold qtrans
  rw [qvec_add]
  exact Lift.translate_add (by simp [Pairs.bracket_apply])

theorem qtrans_neg : qtrans (-v) = (qtrans v)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← qtrans_add, neg_add_cancel, qtrans_zero])

@[simp] theorem diag_zero : diag (d := d) 0 = 1 := by
  simp [diag, show (fun _ : Fin d => (1 : ℂˣ)) = 1 from rfl]

theorem diag_add : diag (j + k) = diag j * diag k := by
  unfold diag
  rw [← map_mul, ← Sp.scale_mul]
  exact congrArg (fun x => Lift.linear (Sp.scale x)) (funext fun i => zpow_add _ (j i) (k i))

theorem diag_neg : diag (-j) = (diag j)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← diag_add, neg_add_cancel, diag_zero])

theorem diag_mul_qtrans :
    diag j * qtrans v = qtrans (fun i => 2 ^ j i * v i) * diag j := by
  refine Lift.ext_cot (fun x => ?_) (fun _ => by simp [Lift.cot_mul])
  rw [Lift.f_mul, Equiv.Perm.mul_apply, Lift.f_mul, Equiv.Perm.mul_apply, qtrans_f, qtrans_f]
  funext i
  cases i <;> simp [mul_add]

theorem place_mul (l n : Fin d → ℕ) :
    place v l * place u n = place (v + (fun i => (2 ^ l i)⁻¹ * u i)) (l + n) := by
  rw [place, place, place, mul_assoc, ← mul_assoc (diag _), diag_mul_qtrans, mul_assoc (qtrans _),
    ← mul_assoc, ← qtrans_add, ← diag_add]
  refine congrArg₂ (fun v j => qtrans v * diag j) (funext fun i => ?_) (funext fun i => ?_)
  · simp
  · simp only [Pi.add_apply, Int.natCast_add, neg_add]

theorem diag_single_one (i : Fin d) :
    diag (Pi.single i 1) = Lift.linear (Sp.squeeze i twoU) := by
  unfold diag Sp.squeeze
  refine congrArg (fun x => Lift.linear (Sp.scale x)) (funext fun a => ?_)
  by_cases h : a = i <;> simp [h]

theorem qtrans_single (i : Fin d) (c : ℝ) :
    qtrans (Pi.single i c) = (Shape.lin (.inr i)).lift (c : ℂ) := by
  have he : qvec (Pi.single i c) = (c : ℂ) • Axis.vec (.inr i) := by
    funext a
    cases a with
    | inr j => simp [Axis.vec_apply]
    | inl j =>
      by_cases h : j = i <;> simp [Axis.vec_apply, Axis.sign, h]
  rw [qtrans, Shape.lift_lin, he]

end

theorem diag_mul_center (j : Fin d → ℤ) (v : Pairs d ℂ) :
    diag j * Lift.center v = Lift.center ((diag j).f v) * diag j := by
  apply Lift.ext_cot <;> intro z
  · simp only [Lift.f_mul, Equiv.Perm.mul_apply, Lift.f_center]
    rw [diag, Lift.f_linear, Lift.f_linear, Lift.f_linear, map_add]
  · simp only [Lift.cot_mul, Lift.cot_center, cot_diag, pq_diag, add_zero, zero_add]

theorem qtrans_mul_center (u : Fin d → ℝ) (v : Pairs d ℂ) :
    qtrans u * Lift.center v = Lift.center (v + qvec u) := by
  have h : qtrans u = Lift.center (qvec u) := by simp [Lift.center, qtrans]
  rw [h, Lift.center_mul_center, pq_qvec, neg_zero, Lift.central_zero, mul_one]

/-! ### Dyadic positions -/

theorem Gateway.shift_binary (g : Gateway A) (mem : ℕ) (i) : Two.IsDyad (g.shift mem i) := by
  rw [shift]
  split
  · exact .inv_two_pow _
  · exact .zero

theorem Score.origin_binary (S : Score A) (l : A.Label) (i) : Two.IsDyad (S.origin l i) :=
  .natCast _

namespace Engine

variable {E : Engine A}

theorem Valid.kickable_head (h : E.Valid) (b c m) : Kickable (E.head b c m) :=
  kickable_place _ _ (fun i => (h.center_bits b c m i).isDyad)

theorem Valid.kickable_port (h : E.Valid) (b c g m) : Kickable (E.port b c g m) :=
  kickable_place _ _ (fun i => (E.score.origin_binary g.label i).add
    (.add (h.pad_bits b c g (g.erase m) i).isDyad (g.shift_binary m i)))

theorem Valid.kickable_src (h : E.Valid) (s : Step A) : Kickable (E.src s) := by
  rw [src]
  cases s.op with
  | inl => exact h.kickable_head ..
  | inr g =>
    dsimp only
    cases A.out g.label
    · exact h.kickable_port ..
    · exact h.kickable_head ..

theorem Run.kickable_loc {s : Step A} {z} (r : E.Run s z) (h : E.Valid)
    {i : ℕ} (hi : i ≤ E.time s.w) : Kickable (E.loc s i) := by
  induction i with
  | zero =>
    rw [r.start]
    exact h.kickable_src s
  | succ i ih =>
    rw [r.step i hi]
    exact .mul (h.score.slots _).kick (ih (Nat.le_of_lt hi))

end Engine

/-! ### Buffer and contact bounds -/

namespace Format

variable (f : Format)

theorem eps_pos : 0 < f.eps := inv_pos.mpr (pow_pos zero_lt_two _)
theorem unit_pos : 0 < f.unit := inv_pos.mpr (pow_pos zero_lt_two _)

theorem eps_le_one : f.eps ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

theorem unit_eq : f.unit = f.eps ^ 2 := by
  rw [eps, unit, Nat.mul_comm, pow_mul, inv_pow]

theorem unit_le : f.unit ≤ f.eps := by
  rw [unit_eq, sq]
  exact mul_le_of_le_one_right f.eps_pos.le f.eps_le_one

end Format

theorem Pulse.k_pos_le (p : Pulse d) (f : Format) {z : Pairs d ℂ} (hz : ‖z‖ ≤ f.eps) :
    ‖(p.pos f).k z‖ ≤ f.unit := by
  have hw (a) : ‖z a‖ ≤ f.eps := (norm_le_pi_norm z a).trans hz
  cases p with
  | turn | double =>
    exact le_trans (le_of_eq norm_zero) f.unit_pos.le
  | square | mix =>
    rw [Pulse.pos, Shape.k_lift, Shape.contact, mul_zero, norm_zero]
    exact f.unit_pos.le
  | cubic i =>
    rw [Pulse.pos, Shape.k_lift, Shape.contact, one_mul, norm_smul, norm_pow]
    calc
      _ ≤ 1 * f.eps ^ 3 :=
        mul_le_mul (by rw [← Rat.norm_cast_real]; norm_num)
          (pow_le_pow_left₀ (norm_nonneg _) (hw _) 3)
          (pow_nonneg (norm_nonneg _) _) zero_le_one
      _ ≤ f.unit := by
        rw [one_mul, pow_succ, ← f.unit_eq]
        exact mul_le_of_le_one_right f.unit_pos.le f.eps_le_one
  | move i =>
    rw [Pulse.pos, Shape.k_lift, Shape.contact, norm_mul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg f.unit_pos.le]
    exact mul_le_of_le_one_right f.unit_pos.le
      ((mul_le_of_le_one_left (norm_nonneg _) (by rw [← Rat.norm_cast_real]; norm_num)).trans
        ((hw _).trans f.eps_le_one))

theorem Pulse.k_act_le (p : Pulse d) (f : Format) (r : Bool) {z : Pairs d ℂ}
    (hz : ‖z‖ ≤ f.eps) (ho : ‖(p.act f r).f z‖ ≤ f.eps) :
    ‖(p.act f r).k z‖ ≤ f.unit := by
  cases r
  · exact p.k_pos_le f hz
  rw [act, Bool.cond_true, Lift.k_inv, norm_neg]
  exact p.k_pos_le f ho

theorem Token.Valid.k_le {t : Token d} {f : Format} {mem wit z}
    (h : t.Valid f mem wit z) : ‖(t.act f mem).k z‖ ≤ f.unit := by
  have hone : ‖(1 : Lift d ℂ).k z‖ ≤ f.unit := (le_of_eq norm_zero).trans f.unit_pos.le
  cases t with
  | pulse p r en =>
    have ho := h.small_out
    rw [act] at ho ⊢
    revert ho
    cases en.read mem
    · exact fun _ => hone
    · exact p.k_act_le f r h.small
  | skip | gate | read => exact hone

private theorem quarter {m : ℕ} (hm : 2 ≤ m) : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 4 := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
    ((by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_right₀ one_le_two hm))

namespace Engine

variable {E : Engine A} {b : Boot} {c : Clock} {mem : ℕ} {g : Gateway A}

/-- A valid gateway is inside the port. -/
theorem Valid.port_mem (h : E.Valid) (hw : E.min ≤ b.width) {z}
    (hg : g.Fits (E.fmt b.width)) (hz : g.Valid (E.fmt b.width) z) :
    (E.port b c g mem).f z ∈ E.score.hole g.label := by
  have h2 := h.min.trans hw
  have hzq := hz.small.trans (quarter (h.a.trans (Nat.le_mul_of_pos_right _ (by omega))))
  rw [Score.hole, Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg zero_le_one]
  rintro (i | i)
  · have hoff : ‖E.portOffset b c g mem i‖ ≤ 1 / 4 + 1 / 4 := by
      rw [portOffset, Pi.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_le_pi_norm _ i).trans ((h.pad ..).trans (quarter h2))
      · rw [Gateway.shift]
        split
        · rw [Real.norm_of_nonneg (by positivity)]
          exact quarter ((by decide : 2 ≤ 4).trans hg.2.2.1)
        · norm_num
    rw [port, Pi.sub_apply, place_f_q, qvec_inl, Pi.add_apply, Complex.ofReal_add,
      add_sub_assoc, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_ofNat, Complex.norm_real]
    have ha := mul_le_mul (inv_le_one_of_one_le₀
      (one_le_pow₀ (n := g.mag) (one_le_two (α := ℝ))))
      ((norm_le_pi_norm z (.inl i)).trans hzq) (norm_nonneg _) zero_le_one
    exact (add_le_add ha hoff).trans (by norm_num)
  · rw [port, Pi.sub_apply, place_f_p, qvec_inr, sub_zero,
      norm_mul, norm_pow, Complex.norm_ofNat]
    exact (hz.momentum i).trans (by norm_num)

end Engine

/-! ### Kickable actions -/

theorem Kickable.qtrans_single (i : Fin d) {c : ℝ} (h : Two.IsDyad c) :
    Kickable (CB.qtrans (Pi.single i c)) := by
  refine .qtrans _ (fun j => ?_)
  rw [Pi.single_apply]
  split
  · exact h
  · exact .zero

theorem Kickable.mix_all (i j : Fin d) :
    Kickable ((Shape.mix (.inr i) (.inr j)).lift 1) := by
  by_cases h : i = j
  · subst j
    rw [Shape.lift_mix_zero rfl]
    exact .one
  · exact .mix _ _ h

theorem Pulse.kickable_pos (p : Pulse d) (f : Format) : Kickable (p.pos f) := by
  cases p with
  | turn => exact .turn _
  | double =>
    rw [Pulse.pos, ← diag_single_one]
    exact .diag _
  | square => exact .square _
  | cubic => exact .cubic _
  | move =>
    rw [Pulse.pos, ← qtrans_single]
    exact .qtrans_single _ (.inv_two_pow _)
  | mix => exact .mix_all _ _

theorem Pulse.kickable_act (p : Pulse d) (f : Format) (r) : Kickable (p.act f r) := by
  cases r
  · exact p.kickable_pos f
  · exact .inv (p.kickable_pos f)

theorem Token.kickable_act (t : Token d) (f : Format) (m : ℕ) :
    Kickable (t.act f m) := by
  cases t with
  | pulse p r en =>
    rw [Token.act]
    cases en.read m
    · exact .one
    · exact p.kickable_act f r
  | skip | gate | read => exact .one

end OAI.MathematicalPhysics.NewtonianGravity.Three.CB

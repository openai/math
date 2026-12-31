module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.CB.Engine

/-!
# Macro execution and assembly specifications

## Macro execution (§CC, §CD)

Macros are sequences of header tokens. Their **plan** (token list) can be given by simple
indexing, public: it does not depend on the private operands or outcomes of computations.
We separate the plan from a **tape** giving a valid execution. Validity records applicability
on a whole domain of the data-bearing continuous variables, and exact lifted transitions
including the `k` component. An execution can be certified in a larger context than the one
used for indexing the plan; this context will typically have additional operands, e.g. the
words encoded on stacks.

`Cert` is validity + computability at each index. The computability requirement for poses is
conveniently imposed everywhere, even off the domain (where the trajectory on that same
branch is not required realized). This makes composition easy also for inverses.

`Exec` is existential over tapes, so one can usually reason only about endpoints at the
caller's level. Composition lemmas include sequential composition, reversing, loops or
sweeps, padding to exact lengths and changing the coordinate frame.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open Filter NC CB

variable {d : ℕ}

/-- Public schedule of tokens in forward order. -/
abbrev Plan (d : ℕ) := List (Token d)

def undo (p : Plan d) : Plan d := p.reverse.map Token.rev

@[simp] theorem length_undo (p : Plan d) : (undo p).length = p.length := by simp [undo]

@[simp] theorem undo_undo (p : Plan d) : undo (undo p) = p := by
  simp [undo, Function.comp_def]

@[ext] structure State (d : ℕ) where
  mem : ℕ
  pose : Lift d ℂ

instance : Inhabited (State d) := ⟨⟨0, 1⟩⟩

/-- Fits memory width and the pose puts the intended domain in the working buffer. -/
def State.In (s : State d) (f : Format) (dom : Set (Pairs d ℂ)) : Prop :=
  s.mem.size ≤ f.width ∧ ∀ z ∈ dom, ‖s.pose.f z‖ ≤ f.eps

/-- Same memory, precompose the pose. -/
def State.frame (s : State d) (x : Lift d ℂ) : State d := ⟨s.mem, s.pose * x⟩

/-- When does the witness matter? -/
def uses : Token d → ℕ → Bool
  | .read _ _ _ i en, m => Token.want en i m
  | _, _ => false

structure Step (f : Format) (t : Token d) (dom : Set (Pairs d ℂ))
    (s s' : State d) (w : ℕ) : Prop where
  fits : t.Fits f
  valid (z) (hz : z ∈ dom) : t.Valid f s.mem w (s.pose.f z)
  mem : t.next s.mem w = s'.mem
  pose : t.act f s.mem * s.pose = s'.pose
  /-- Choose witness 0 if not needed (convention for uniqueness). -/
  unused : uses t s.mem = false → w = 0

@[ext] structure Tape (d : ℕ) where
  state : ℕ → State d
  wit : ℕ → ℕ
  deriving Inhabited

def Tape.frame (t : Tape d) (x : Lift d ℂ) : Tape d :=
  ⟨fun i => (t.state i).frame x, t.wit⟩

structure Valid (f : Format) (p : Plan d) (dom : Set (Pairs d ℂ))
    (s s' : State d) (t : Tape d) : Prop where
  start : t.state 0 = s
  stop : t.state p.length = s'
  ok (i : ℕ) (hi : i ≤ p.length) : (t.state i).In f dom
  step (i : ℕ) (hi : i < p.length) : Step f p[i] dom (t.state i) (t.state (i + 1)) (t.wit i)

/-! ### Prediction and family-level certification -/

variable {α : Type}

/-- Memory and pose evaluation in mode `m`. -/
@[nc_pred] structure RunsState (m : Mode) (C : Ctx α) (s : α → State d) : Prop where
  mem : Runs m C (fun a => (s a).mem)
  pose : RunsLift m C (fun a => (s a).pose)

/-- A predictable valid tape.

Lengths have to be NC in this context even for prediction in rate mode.
Thus locating a breakpoint does not use any space rate. No requirement
here on indexing the plan itself: that requirement (`Index .nc`) will
usually be checked independently in a smaller context. -/
structure Cert (m : Mode) (C : Ctx α) (f : α → Format) (p : α → Plan d)
    (dom : α → Set (Pairs d ℂ)) (s s' : α → State d) (t : α → Tape d) : Prop where
  valid : ∀ᶠ a in C.l, Valid (f a) (p a) (dom a) (s a) (s' a) (t a)
  length : Runs .nc C (fun a => (p a).length)
  state {β : Type} {D : Ctx β} {k : β → α} (e : Ext C D k)
      {i : β → ℕ} (hi : Runs .nc D i)
      (range : ∀ᶠ b in D.l, i b ≤ (p (k b)).length) :
    RunsState m D (fun b => (t (k b)).state (i b))
  wit : Each m C (fun a => (p a).length) (fun a => (t a).wit)

/-- Macro execution in a context. -/
def Exec (m : Mode) (C : Ctx α) (f : α → Format) (p : α → Plan d)
    (dom : α → Set (Pairs d ℂ)) (s s' : α → State d) : Prop :=
  ∃ t, Cert m C f p dom s s' t

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

/-!
## Strict paths and decks

For composing runs of tokens and gateways. A path recorded here is
* in slot units (not token units),
* physical-forward (one can of course traverse it in either direction),
* in the prescribed through lifts, exactly (without bias),
* recording the lift at each location, from **common** coordinates which can
  e.g. be offsets in a frame at a macro boundary.

`StrictPath.On` is its validity on a test domain. We deliberately don't bake in
any goodness or contact size bounds: e.g. if you know a good starting (or
ending) lift, you get good lifts and can bound contacts throughout by telescoping,
using uniform bounds for each instruction’s contact on its domain.

The assignment of token schedules to counter values is recorded in `Deck`.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open CB

variable {d : ℕ} {A : Alphabet d} {E : Engine A}

structure StrictPath (E : Engine A) where
  len : ℕ
  tag : ℕ → E.score.Tag
  loc : ℕ → Lift d ℂ

namespace StrictPath

instance : Inhabited (StrictPath E) :=
  ⟨⟨0, E.tag ⟨default, default, .inl .skip, 0, 0⟩, fun _ => 1⟩⟩

variable (p : StrictPath E)

def start : Lift d ℂ := p.loc 0
def stop : Lift d ℂ := p.loc p.len

structure On (dom : Set (Pairs d ℂ)) (len : ℕ) (src dst : Lift d ℂ) : Prop where
  length : p.len = len
  start : p.start = src
  stop : p.stop = dst
  step : ∀ i < p.len, p.loc (i + 1) = (E.score.slot (p.tag i)).act * p.loc i
  mem : ∀ i < p.len, ∀ z ∈ dom, (p.loc i).f z ∈ (E.score.slot (p.tag i)).dom
  bound : ∀ i ≤ p.len, ∀ z ∈ dom, ‖(p.loc i).f z‖ ≤ E.C + 1

def append (q : StrictPath E) : StrictPath E where
  len := p.len + q.len
  tag i := if i < p.len then p.tag i else q.tag (i - p.len)
  loc i := if i < p.len then p.loc i else q.loc (i - p.len)

/-- Change frame of reference. -/
def right (x : Lift d ℂ) : StrictPath E :=
  {p with loc := fun i => p.loc i * x}

end StrictPath

open NC Filter

/-- Computability of a strict path. -/
@[nc_pred] structure RunsPath {α : Type} (m : Mode) (C : Ctx α)
    (p : α → StrictPath E) : Prop where
  len : Runs .nc C (fun a => (p a).len)
  tag : Each m C (fun a => (p a).len) (fun a => (p a).tag)
  loc {β : Type} {D : Ctx β} {k : β → α} (e : Ext C D k)
      {i : β → ℕ} (hi : Runs .nc D i)
      (range : ∀ᶠ b in D.l, i b ≤ (p (k b)).len) :
    RunsLift m D (fun b => (p (k b)).loc (i b))

/-- ROM contents at consecutive counter values in one lane (units of tokens or
gateways). The right endpoint can be `2 ^ width`; there is no entry there. -/
structure Deck (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ)
    (block : List (Op A)) : Prop where
  large : E.min ≤ b.width
  fits : b.Fits
  room : off + block.length ≤ 2 ^ b.width
  decode (i : ℕ) (hi : i < block.length) : E.Decodes b ⟨lane, off + i⟩ block[i]

/-- Counter at a juncture within the lane or at lane's end (in which case
wrap and update lane). -/
def wrap (b : Boot) (lane : Bool) (off mem : ℕ) : Clock :=
  if off = 2 ^ b.width then ⟨lane ^^ mem.testBit 0, 0⟩ else ⟨lane, off⟩

/-- Placement at such a juncture. -/
def seam (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ) (s : State d) : Lift d ℂ :=
  E.head b (wrap b lane off s.mem) s.mem * s.pose

/-- Placement at port side of a gateway. -/
def mouth (E : Engine A) (b : Boot) (lane : Bool) (off : ℕ) (g : Gateway A)
    (s : State d) : Lift d ℂ :=
  E.port b ⟨lane, off⟩ g s.mem * s.pose

def block (p : Plan d) : List (Op A) := p.map Sum.inl

@[simp] theorem length_block (p : Plan d) : (block (A := A) p).length = p.length :=
  List.length_map _

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

/-!
## Reversible bit-query assembly on the tablet: specification (§CC–CD)

Issue a macro when memory is clean from a certain address onwards. First available
clean bits go to reversible simulation, then one dedicated temporary bit and a shuttle
bit. The shuttle brings in a bit by a supplied macro (restoring stack positions etc.).
This is the operand-read routine; it can use clean bits above the shuttle for scratch.

Like other macros, this can be certified at an arbitrary snapshot index, even if that
falls inside a call to the read routine. The traversal itself can consult any operand bit
even outside the intended addresses of the algorithm. Offer it a *readable* word.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

open Filter NC CB

structure Request where
  q : ℕ
  n : ℕ
  addr : ℕ
  prog : ℕ
  target : ℕ
  base : ℕ
  /-- Length of oracle word. -/
  bits : ℕ
  /-- Max length of each read macro. -/
  pad : ℕ
  deriving Inhabited

namespace Request

/-- Address of the shuttle (the highest memory bit used outside read macros). -/
def shuttle (r : Request) (K : ℕ) := r.base + K * (r.q + 1) + 1

/-- Condition on memory `mem` at a read. -/
def Allowed (r : Request) (K init mem : ℕ) : Prop :=
  mem.size ≤ r.shuttle K ∧
  ∀ i < r.base, i ≠ r.target → mem.testBit i = init.testBit i

/-- The machine returns the desired answer in budget, and the operands and memory fit. -/
structure Good (r : Request) (K : ℕ) (M : Machine) (f : Format) (init o : ℕ) (b : Bool) :
    Prop where
  target : r.target < r.base
  clean : init.size ≤ r.base
  room : r.shuttle K < f.width
  bits : o.size ≤ r.bits
  halts : M.Halts o.testBit r.q Set.univ (M.init r.n r.addr r.prog) b

/-- Parameters for generating the plan or predicting execution. -/
structure Public {α : Type} (C : Ctx α) (r : α → Request) : Prop where
  q : Runs .nc C (fun a => (r a).q)
  n : Runs .nc C (fun a => (r a).n)
  addr : Runs .nc C (fun a => (r a).addr)
  prog : Runs .nc C (fun a => (r a).prog)
  target : Runs .nc C (fun a => (r a).target)
  base : Runs .nc C (fun a => (r a).base)
  bits : Runs .nc C (fun a => (r a).bits)
  pad : Runs .nc C (fun a => (r a).pad)

end Request

variable {d : ℕ} {α : Type}

/-- Toggle just a memory bit. -/
def State.toggle (s : State d) (i : ℕ) (b : Bool) : State d :=
  {s with mem := Rev.toggle s.mem i b}

/-- Operand-read execution specification. Use one macro for each index in
the operand word, with the effect of toggling the shuttle by that bit.
At input, the shuttle and higher memory are clean; the lower bits may differ
from the original memory only in the target and from `base` onwards.
As usual prediction is checked in a context which has the needed data;
access to read macros (their token lists) without the operand word is a
separate hypothesis for `Assembler.index`. -/
def Reads (K : ℕ) (m : Mode) (C : Ctx α) (f : α → Format)
    (r : α → Request) (read : α → ℕ → Plan d) (o : α → ℕ)
    (dom : α → Set (Pairs d ℂ)) (s : α → State d) : Prop :=
  ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext C D p →
    ∀ ⦃i : β → ℕ⦄, Runs .nc D i → (∀ᶠ a in D.l, i a < (r (p a)).bits) →
    ∀ ⦃mem : β → ℕ⦄, Runs m D mem →
    (∀ᶠ a in D.l, (r (p a)).Allowed K (s (p a)).mem (mem a)) →
    (∀ᶠ a in D.l, (read (p a) (i a)).length ≤ (r (p a)).pad) ∧
      Exec m D (fun a => f (p a)) (fun a => read (p a) (i a)) (fun a => dom (p a))
        (fun a => ⟨mem a, (s (p a)).pose⟩)
        (fun a => State.toggle ⟨mem a, (s (p a)).pose⟩ ((r (p a)).shuttle K)
          ((o (p a)).testBit (i a)))

/-- Query assembler, including exact length. Index and correctness
for families; when executing a good request at a valid state, assume
operand reads as in `Reads`.

The plan can be indexed using only the request and plans of reads.
Rate accounting in `exec`:
* the oracle word is known at rate `oCost`;
* mode budget (`rate`) covers `oCost` plus a constant times the rate of allocated
  space `q`;
* the input memory and pose are computable at this budget;
* executions of read macros can be certified at the same budget.
In particular there's no surcharge depending on the rate for the pose, and no surcharge
proportional to width of the **whole** memory.
-/
structure Assembler (M : Machine) where
  K : ℕ
  cost : ℕ
  asm {d : ℕ} (r : Request) (read : ℕ → Plan d) : Plan d
  length {d : ℕ} (r) (read : ℕ → Plan d) :
    (asm r read).length = 2 ^ (K * (r.q + 1)) * (4 * r.pad + 7)
  index {d : ℕ} {α : Type} {C : Ctx α} {r : α → Request} {read : α → ℕ → Plan d}
      (pub : Request.Public C r) (poly : C.Poly (fun a => (r a).q))
      (rd : ∀ ⦃β : Type⦄ ⦃D : Ctx β⦄ ⦃p : β → α⦄, Ext C D p →
        ∀ ⦃i : β → ℕ⦄, Runs .nc D i → (∀ᶠ a in D.l, i a < (r (p a)).bits) →
          Index .nc D (fun a => read (p a) (i a))) :
    Index .nc C (fun a => asm (r a) (read a))
  exec {d : ℕ} {α : Type} {C : Ctx α} {rate oCost qRate : ℝ} {f : α → Format}
      {r : α → Request} {read : α → ℕ → Plan d} {o : α → ℕ} {b : α → Bool}
      {dom : α → Set (Pairs d ℂ)} {s : α → State d}
      (pub : Request.Public C r) (poly : C.Poly (fun a => (r a).base))
      (oracle : Runs (.rate oCost) C o)
      (alloc : RateBound C.l C.n qRate (fun a => (r a).q))
      (hO : 0 ≤ oCost) (hQ : 0 ≤ qRate)
      (budget : oCost + cost * qRate ≤ rate)
      (runs : RunsState (.rate rate) C s)
      (ok : ∀ᶠ a in C.l, (s a).In (f a) (dom a) ∧
        (r a).Good K M (f a) (s a).mem (o a) (b a))
      (rd : Reads K (.rate rate) C f r read o dom s) :
    Exec (.rate rate) C f (fun a => asm (r a) (read a)) dom s
      (fun a => (s a).toggle (r a).target (b a))

def AssemblerTheorem : Prop := ∀ M : Machine, Nonempty (Assembler M)

end OAI.MathematicalPhysics.NewtonianGravity.Three.Macro

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.CC

open Filter NC Macro CB Rev

/-- Dyadic coefficient. -/
def coin (neg : Bool) (depth : ℕ) : ℝ :=
  bif neg then -(2 ^ depth)⁻¹ else (2 ^ depth)⁻¹

/-- Coin minter. The plan and length are public. For prediction of
the tape we can use the input header state. The plan restores the header
and acts as the desired shear (or identity if not enabled), including
the lift. -/
structure Mint (d R : ℕ) where
  cost : ℕ
  start : ℕ
  plan (shift : ℕ) (s : Shape d) (neg : Bool) (depth : ℕ) (en : Wire) : Plan d
  length (shift s neg depth en) :
    (plan shift s neg depth en).length = cost * (shift + 1)
  index {α : Type} {C : Ctx α} {shift : α → ℕ}
      {s : α → Shape d} {neg : α → Bool} {depth : α → ℕ} {en : α → Wire}
      (rshift : Runs .nc C shift) (poly : C.Poly shift)
      (rs : Runs .nc C s) (rn : Runs .nc C neg)
      (rd : Runs .nc C depth) (re : Runs .nc C en) :
    Index .nc C (fun a => plan (shift a) (s a) (neg a) (depth a) (en a))
  exec {α : Type} {m : Mode} {C : Ctx α} {f : α → Format}
      {s : α → Shape d} {neg : α → Bool} {depth : α → ℕ} {en : α → Wire}
      {mem : α → ℕ}
      (rf : Runs .nc C f) (poly : C.Poly (fun a => (f a).shift))
      (rs : Runs .nc C s) (rn : Runs .nc C neg)
      (rd : Runs .nc C depth) (re : Runs .nc C en) (rm : Runs m C mem)
      (ok : ∀ᶠ a in C.l, start ≤ (f a).shift ∧
        (en a).Fits (f a).width ∧ (mem a).size ≤ (f a).width ∧
        depth a ≤ R * (f a).shift ∧
        ((en a).read (mem a) → (s a).degree < 2 → 6 * (f a).shift ≤ depth a)) :
    Exec m C f (fun a => plan (f a).shift (s a) (neg a) (depth a) (en a))
      (fun a => { z | ‖z‖ ≤ (f a).unit ^ 3 })
      (fun a => ⟨mem a, 1⟩)
      (fun a => ⟨mem a, (s a).lift (if (en a).read (mem a) then coin (neg a) (depth a) else 0)⟩)

def Minting : Prop :=
  ∀ d, 2 ≤ d → ∀ R, Nonempty (Mint d R)

end OAI.MathematicalPhysics.NewtonianGravity.Three.CC

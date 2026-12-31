module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Mask.Emulation
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Knobs
public import OAI.MathematicalPhysics.NewtonianGravity.Wide

/-!
# Digital interface of Block CG

Before supplying any Hamiltonian data, the protected-tick compiler
takes a `Recurrent` program (emitting a hatch at reset) and gives
a `Controller`:

* a bottom level program of pulses,
* a journal of its states for the expansion of the reset step, with
  two indices for cutting at the first and last hatch.

Both are cheaply indexed. This way we can set up not only the
packet ticks but also terminals needing to know the state of the
packet at the junction.

We also define the filter for uniform estimates over states of a machine.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

namespace Knobs

/-- Segment count; K of the manuscript. -/
abbrev segments (k : Knobs) : ℕ := k.K ^ 2

def segWidth (k : Knobs) (n : ℕ) : ℕ :=
  ⌈k.lo 14500 * n / k.segments⌉₊

end Knobs

namespace Mask
open NC Filter

variable {ι A : Type} {K : ℕ}

/-- A hatch journal. `len` will be the length of *every* emulated
top-level step in bottom ticks. -/
structure Journal where
  len : ℕ
  snap : ℕ → State
  first : ℕ
  last : ℕ

structure Journal.OK (j : Journal) (M : Mealy K A) (blank hatch : A) : Prop where
  valid : ∀ t, t ≤ j.len → M.Valid (j.snap t)
  next : ∀ t, t < j.len → M.step (j.snap t) = j.snap (t + 1)
  first_le : j.first ≤ j.last
  last_lt : j.last < j.len
  at_first : M.emit (j.snap j.first) = hatch
  at_last : M.emit (j.snap j.last) = hatch
  before : ∀ t, t < j.first → M.emit (j.snap t) = blank
  after : ∀ t, j.last < t → t < j.len → M.emit (j.snap t) = blank

structure Journal.Easy (C : Ctx ι) (j : ι → Journal) : Prop where
  len : Runs .nc C (fun i => (j i).len)
  first : Runs .nc C (fun i => (j i).first)
  last : Runs .nc C (fun i => (j i).last)
  snap : Access C (fun i => (j i).snap)

structure Controller (A : Type) where
  prog : Program (arity A) A
  journal : Journal

namespace Controller

abbrev machine (c : Controller A) (k : Knobs) (n : ℕ) (blank : A) : Mealy k.segments A :=
  c.prog.toMealy k.segments (k.segWidth n) blank

structure OK (c : Controller A) (k : Knobs) (n : ℕ) (blank hatch : A) : Prop where
  prog : c.prog.OK (k.segments * k.segWidth n)
  journal : c.journal.OK (c.machine k n blank) blank hatch
  short : (c.journal.len.size : ℝ) ≤ k.lo 36000 * n

structure Easy [Finite A] (C : Ctx ι) (c : ι → Controller A) : Prop where
  prog : Program.Easy C (fun i => (c i).prog)
  journal : Journal.Easy C (fun i => (c i).journal)

end Controller

/-- Compilation input conditions. -/
structure Input [Encode A] (C : Ctx ι) (k : Knobs) (hatch : A) (R : ι → Recurrent A) :
    Prop where
  tends : Tendsto C.n C.l atTop
  easy : Recurrent.Easy C R
  ok : ∀ᶠ i in C.l, ∀ cap, ⌈k.mem * C.n i⌉₊ ≤ cap → (R i).OK cap
  reset : ∀ᶠ i in C.l, (R i).emit 0 = hatch

/-- Compilation output conditions (digital part). -/
structure Output [Finite A] (C : Ctx ι) (k : Knobs) (blank hatch : A)
    (c : ι → Controller A) : Prop where
  easy : Controller.Easy C c
  ok : ∀ᶠ i in C.l, (c i).OK k (C.n i) blank hatch

/-! ## Uniformity in states -/

/-- For estimates uniform over valid states (machine invocations). -/
abbrev calls (l : Filter ι) (M : ι → Mealy K A) : Filter (ι × State) :=
  wide l (fun i => {x | (M i).Valid x})

variable {l : Filter ι} {M : ι → Mealy K A}

theorem eventually_calls {P : ι × State → Prop} :
    (∀ᶠ z in calls l M, P z) ↔ ∀ᶠ i in l, ∀ x, (M i).Valid x → P (i, x) :=
  eventually_wide

theorem calls_fst : Tendsto Prod.fst (calls l M) l := wide_fst

theorem calls_valid : ∀ᶠ z in calls l M, (M z.1).Valid z.2 := wide_mem

theorem tendsto_calls {β : Type} {u : Filter β} {p : β → ι × State} :
    Tendsto p u (calls l M) ↔
      Tendsto (fun b => (p b).1) u l ∧ ∀ᶠ b in u, (M (p b).1).Valid (p b).2 :=
  tendsto_wide

/-! ## Boundary-correction contract

This is the handoff between digital and dynamical arguments.
The following combinatorial properties of a traversal encapsulate
the two shifts at one layer of the masking scheme.
-/

/-- Distinguished symbols and nominal reversal. -/
structure Symbols (A : Type) where
  blank : A
  hatch : A
  rev : A → A

structure Symbols.OK (L : Symbols A) : Prop where
  ne : L.blank ≠ L.hatch
  rev_blank : L.rev L.blank = L.blank
  rev_hatch : L.rev L.hatch = L.hatch
  rev_rev : Function.Involutive L.rev

/-- Symbol to emit when the running nominal action changes. -/
def Symbols.jump (L : Symbols A) (u : A) : Bool → Bool → A
  | false, false | true, true => L.blank
  | false, true => u
  | true, false => L.rev u

/-- One traversal of parent ticks for each child state `x`. -/
structure Bridge where
  len : ℕ
  /-- Parent state at time t. -/
  snap : ℕ → State → State
  /-- Nominal action so far is child's command (else identity). -/
  flip : ℕ → Bool
  /-- Tick charged to the next state? -/
  across : ℕ → Bool
  /-- The full population charged at x (time-indexed). -/
  charge : ℕ → State → State

def bridgeSpread (D w : ℕ) : ℕ := 1000 * (D + 1) * (w + 1)

/-- Segment sparse on each pointer slice. -/
def Mealy.Local {E : Type} [AddCommGroup E] (M : Mealy K A) (w : ℕ) (H : State → E) : Prop :=
  ∀ p, p < M.len → Sparse K M.width w (fun x => H (p, x))

namespace Bridge
variable (b : Bridge)

/-- Nominal transport for the charged population. -/
def paid (t : ℕ) : Bool :=
  if b.across t then false else b.flip t

structure OK (L : Symbols A) (P M : Mealy K A) (T D : ℕ) : Prop where
  pos : 0 < b.len
  valid : ∀ t, t ≤ b.len → ∀ x, M.Valid x → P.Valid (b.snap t x)
  next : ∀ t, t < b.len → ∀ x, M.Valid x → P.step (b.snap t x) = b.snap (t + 1) x
  stop : ∀ x, M.Valid x → b.snap b.len x = b.snap 0 (M.step x)
  flip_start : b.flip 0 = false
  flip_stop : b.flip b.len = true
  jump : ∀ t, t < b.len → ∀ x, M.Valid x →
    P.emit (b.snap t x) = L.jump (M.emit x) (b.flip t) (b.flip (t + 1))
  charge_valid : ∀ t, t < b.len → ∀ x, M.Valid x → P.Valid (b.charge t x)
  charge_eq : ∀ t, t < b.len → ∀ x, M.Valid x →
    b.snap t x = b.charge t (if b.across t then M.step x else x)
  flip_across : ∀ t, t < b.len → b.across t = true → b.flip t = true
  across_blank : ∀ t, t < b.len → b.across t = true →
    ∀ x, M.Valid x → P.emit (b.charge t x) = L.blank
  privacy {E : Type} [AddCommGroup E] (H : Bool → State → E)
    (hs : ∀ a, P.Local T (H a)) : ∀ x y, M.Valid x → M.Valid y → M.emit x = M.emit y →
      ∑ t ∈ Finset.range b.len, H (b.paid t) (b.charge t x) =
      ∑ t ∈ Finset.range b.len, H (b.paid t) (b.charge t y)
  pull {E : Type} [AddCommGroup E] (H : State → E) (w) (hs : P.Local w H) :
    ∀ t, t < b.len →
      M.Local (bridgeSpread D w) (fun x => H (b.charge t x)) ∧
      M.Local (bridgeSpread D w) (fun x => H (b.snap t x))

structure Easy (C : Ctx ι) (b : ι → Bridge) : Prop where
  len : Runs .nc C (fun i => (b i).len)
  snap : Access C (fun i (z : ℕ × State) => (b i).snap z.1 z.2)
  flip : Access C (fun i => (b i).flip)
  across : Access C (fun i => (b i).across)
  charge : Access C (fun i (z : ℕ × State) => (b i).charge z.1 z.2)

end Bridge

/-! ## The digital tower -/

structure Front where
  /-- Number of bottom ticks per invocation. -/
  len : ℕ
  /-- Boundary encoding down to the bottom machine. -/
  encode : State → State

def Front.id : Front := ⟨1, fun x => x⟩

def Front.via (f : Front) (b : Bridge) : Front :=
  ⟨b.len * f.len, fun x => f.encode (b.snap 0 x)⟩

/-- Number of layers, ample to reach the letter accuracy. -/
def layers (k : Knobs) : ℕ := k.ord 12700

def privacy (k : Knobs) : ℕ := k.ord 29000 * k.K

/-- Segment-dependency bound at layer j. No constraint at top layer. -/
def deps (A : Type) (k : Knobs) (j : ℕ) : ℕ :=
  if j < layers k then arity A else k.segments

/-- Time cost bound (very small exponent in L). -/
def Short (k : Knobs) (n len : ℕ) : Prop :=
  (len.size : ℝ) ≤ k.lo 36000 * n

structure NodeOK [Encode A] (C : Ctx ι) (k : Knobs) (j : ℕ)
    (M : ι → Mealy k.segments A) (f : ι → Front) : Prop where
  le : j ≤ layers k
  easy : Mealy.Easy C M
  ok : ∀ᶠ i in C.l, (M i).OK (deps A k j)
  pos : ∀ᶠ i in C.l, 0 < (f i).len
  short : ∀ᶠ i in C.l, Short k (C.n i) (f i).len

/-- A tower of bridges. The bottom and front (current level)
are explicit, as is the number of layers so far. -/
inductive Tower [Encode A] (C : Ctx ι) (k : Knobs) (L : Symbols A)
    (B : ι → Mealy k.segments A) :
    ℕ → (ι → Mealy k.segments A) → (ι → Front) → Type where
  | nil (base : NodeOK C k 0 B (fun _ => .id)) :
      Tower C k L B 0 B (fun _ => .id)
  | step {j : ℕ} {P M : ι → Mealy k.segments A} {f : ι → Front}
      (t : Tower C k L B j P f)
      (b : ι → Bridge) (easy : Bridge.Easy C b)
      (ok : ∀ᶠ i in C.l,
        (b i).OK L (P i) (M i) (privacy k) (deps A k (j + 1)))
      (short : ∀ᶠ i in C.l, Short k (C.n i) (b i).len)
      (node : NodeOK C k (j + 1) M (fun i => (f i).via (b i))) :
      Tower C k L B (j + 1) M (fun i => (f i).via (b i))

/-- A full tower for R, with hatch endpoints encoded as claimed. -/
def HasTower [Encode A] (C : Ctx ι) (k : Knobs) (L : Symbols A)
    (R : ι → Recurrent A) (c : ι → Controller A) : Prop :=
  ∃ m : ι → ℕ, ∃ f : ι → Front,
    Nonempty (Tower C k L (fun i => (c i).machine k (C.n i) L.blank) (layers k)
      (fun i => (R i).toMealy k.segments (m i)) f) ∧
    ∀ᶠ i in C.l,
      ⌈k.mem * C.n i⌉₊ ≤ k.segments * m i ∧
      let j := (c i).journal
      (f i).len = j.len ∧
      (f i).encode (0, 0) = j.snap 0 ∧
      (f i).encode (0, (R i).fwd 0) = j.snap j.len

def TowerTheorem : Prop :=
  ∀ {A : Type} [Finite A] [Encode A] (L : Symbols A), L.OK →
    ∀ᶠ k in hierarchy, ∀ {ι : Type} (C : Ctx ι) (R : ι → Recurrent A),
      Input C k L.hatch R →
        ∃ c, Output C k L.blank L.hatch c ∧
          ∀ {κ : Type} {D : Ctx κ} {p}, Ext C D p →
            HasTower D k L (R ∘ p) (c ∘ p)

end Mask
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Context for predicting with the machine state as additional operand

This uses the filter `calls` (uniformity over valid states).
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Mask
open NC

variable {ι A : Type} {K : ℕ} (C : Ctx ι) (B : ι → Mealy K A)

def SmallState : Prop :=
  IsPoly (calls C.l B) (C.n ∘ Prod.fst) (fun x => (code x.2).size)

open Classical in
/-- Operand pair (input, machine state), when states have polynomial size
(as for easy machines). -/
def callCtx : Ctx (ι × State) where
  l := calls C.l B
  n := C.n ∘ Prod.fst
  inp := if SmallState C B then (fun x => code (C.inp x.1, x.2)) else (C.inp ∘ Prod.fst)
  small := by
    split
    · next h =>
        change IsPoly _ _ _ at h
        exact ((IsPoly.const 2).mul ((C.small.pull calls_fst).max h)).mono
          (.of_forall fun _ => size_weave ..)
    · exact C.small.pull calls_fst

theorem SmallState.inp {C : Ctx ι} {B : ι → Mealy K A} (h : SmallState C B) :
    (callCtx C B).inp = fun x => code (C.inp x.1, x.2) :=
  ite_eq_left h

end OAI.MathematicalPhysics.NewtonianGravity.Three.Mask

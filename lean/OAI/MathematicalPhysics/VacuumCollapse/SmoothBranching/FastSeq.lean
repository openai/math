module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Algebra.Field.Rat
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Rat.Encodable

/-!
# Supplying sequences for prescription

In the simultaneous prescription application, we need sequences of rational
settings that can actually be calculated in our machine model. Our script format `FastSeq` allows:

* Polynomial time in year number (`FastSeq.stack`).
* Bounded simulations using Mathlib's `Nat.Partrec.Code.evaln`, with a pacing
  rule. Then `FastSeq.slowdown` gives suitable sequences from a pair of
  computable sequences, both slowed by a common monotone surjection (so no
  values lost even if not convergent). This is the slowdown method in the
  proof of the Simultaneous prescription theorem.

We don't need to identify these classes. Instead, `Exec.Fast` handles both
in the verification of the actual needed resource bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Nat.Partrec (Code)

namespace FastSeq

/-! ## Paced simulation -/

def advance (c : Code) (n i : ℕ) : ℕ :=
  Option.casesOn (Code.evaln (n + 1) c (i + 1)) i (fun _ => i + 1)

/-- At each step, advance if we can evaluate at the next position. -/
def position (c : Code) : ℕ → ℕ :=
  Nat.rec 0 (advance c)

theorem position_step (c : Code) (n : ℕ) :
    position c (n + 1) = (Code.evaln (n + 1) c (position c n + 1)).elim
      (position c n) (fun _ => position c n + 1) := by
  change advance c n (position c n) = _
  unfold advance
  cases Code.evaln (n + 1) c (position c n + 1) <;> rfl

def rational (n : ℕ) : ℚ :=
  ((n.unpair.1 : ℚ) - n.unpair.2.unpair.1) / n.unpair.2.unpair.2

structure Paced where
  fallback : ℚ
  code : Code
  channel : Option Bool

def select (channel : Bool) (n : ℕ) : ℚ :=
  rational (cond channel n.unpair.2 n.unpair.1)

/-- Evaluate at current position. Choose one channel of the output;
use a constant fallback on failure or for constant sequences. -/
def Paced.output (s : Paced) (n : ℕ) : ℚ :=
  s.channel.elim s.fallback fun b =>
    (Code.evaln n s.code (position s.code n)).elim s.fallback (select b)

/-! ## Polynomial time

Here is our convention for specifying a polynomial-time script: numerator
(as a difference of two naturals) and denominator each produced by such a
machine. This is a standard bit model. As usual, "polynomial in n" is in
the value of n (year number), *not* its bit length.

The machine has finite control and three stacks of bits, modeled as three
natural numbers. It starts with (n,0,0); returns the first stack. It can
test zero and read the low bit; it can pop (divide by 2), push a 0 or 1,
or leave unchanged. Thus it can use stacks that have an implicit infinite
zero tail, or implement usual finite stacks (e.g., encode the empty stack
by a bottom-marker 1; to test for this marker as opposed to a bit 1, pop
and check zero).

For orientation against Turing models:

* A single tape fits in stacks 2 and 3: left of head on one, head through
  right on the other (fixed bits per symbol; blank all-zero). One move
  takes constant stack steps: read/write/transfer a head symbol by finite
  control.
* Easy I/O convention: binary (high bit at left), n=0 empty, with end
  delimiter; machine returning with head at start of output. Pop input
  from stack 1 through exhaustion (low bit first), push symbols onto stack
  3 above delimiter. Transfer output bits from stack 3 to stack 1 till
  delimiter. Pad remaining time by idling.
* Conversely stack operations clearly take polynomial time on tape
  (bit lengths polynomial; clock computable in polynomial time).

We need no model conversion results in Lean.
-/

namespace Stack

/-- Test zero; otherwise read low bit. -/
def peek (n : ℕ) : Fin 3 :=
  if n = 0 then 0
  else if n % 2 = 0 then 1
  else 2

def act (a : Fin 4) (n : ℕ) : ℕ :=
  if a = 0 then n
  else if a = 1 then n / 2
  else if a = 2 then n * 2
  else n * 2 + 1

abbrev Table (m : ℕ) :=
  Fin (m + 1) → Fin 3 → Fin 3 → Fin 3 → Fin (m + 1) × Fin 4 × Fin 4 × Fin 4

end Stack

/-- Polynomial-time machine. Clock parameter k, states 0..m, transition table. -/
structure Stack where
  k : ℕ
  m : ℕ
  table : Stack.Table m

namespace Stack

structure State (m : ℕ) where
  pc : Fin (m + 1)
  x : ℕ
  y : ℕ
  z : ℕ

variable (p : Stack)

def instruction (s : State p.m) :=
  p.table s.pc (peek s.x) (peek s.y) (peek s.z)

def step (s : State p.m) : State p.m :=
  let i := p.instruction s
  ⟨i.1, act i.2.1 s.x, act i.2.2.1 s.y, act i.2.2.2 s.z⟩

def run (n : ℕ) : ℕ → State p.m :=
  Nat.rec ⟨0, n, 0, 0⟩ (fun _ => p.step)

def output (n : ℕ) : ℕ :=
  (p.run n ((n + p.k) ^ p.k)).x

end Stack

/-! ## Specifying a script -/

inductive Source where
  | paced (s : Paced)
  | stack (f g h : Stack)

def Source.output : Source → ℕ → ℚ
  | .paced s => s.output
  | .stack f g h => fun n => ((f.output n : ℚ) - g.output n) / h.output n

instance : Countable Source := by
  have : Countable Paced := Function.Surjective.countable
    (f := fun p : ℚ × Code × Option Bool => Paced.mk p.1 p.2.1 p.2.2)
    (fun s => ⟨(s.fallback, s.code, s.channel), rfl⟩)
  have : Countable Stack := Function.Surjective.countable
    (f := fun p : ℕ × (Σ m, Stack.Table m) => Stack.mk p.1 p.2.1 p.2.2)
    (fun s => ⟨(s.k, ⟨s.m, s.table⟩), rfl⟩)
  let mk : Paced ⊕ (Stack × Stack × Stack) → Source :=
    Sum.elim Source.paced (fun p => .stack p.1 p.2.1 p.2.2)
  exact Function.Surjective.countable (f := mk) (fun
    | .paced s => ⟨.inl s, rfl⟩
    | .stack f g h => ⟨.inr (f, g, h), rfl⟩)

end FastSeq

/-- A sequence given by polynomial-time machines or paced bounded simulation. -/
def FastSeq (a : ℕ → ℚ) : Prop :=
  ∃ s : FastSeq.Source, s.output = a

namespace FastSeq

theorem const (q : ℚ) : FastSeq (fun _ => q) :=
  ⟨.paced ⟨q, .zero, none⟩, rfl⟩

theorem stack (f g h : Stack) :
    FastSeq (fun n => ((f.output n : ℚ) - g.output n) / h.output n) :=
  ⟨.stack f g h, rfl⟩

/-! ## Slowdown -/

/-- Presentation using computable numerators (as differences) and denominators. -/
def Presented (a : ℕ → ℚ) : Prop :=
  ∃ f g h : ℕ → ℕ, Computable f ∧ Computable g ∧ Computable h ∧
    ∀ n, a n = ((f n : ℚ) - g n) / h n

private theorem packed {a : ℕ → ℚ} (ha : Presented a) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, rational (f n) = a n := by
  obtain ⟨p, q, r, hp, hq, hr, h⟩ := ha
  exact ⟨_, Primrec₂.natPair.to_comp.comp hp (Primrec₂.natPair.to_comp.comp hq hr),
    fun n => by simp [h, rational]⟩

theorem position_computable (c : Code) : Computable (position c) := by
  have ha : Primrec₂ (advance c) :=
    .mk (.option_casesOn
      (Code.primrec_evaln.comp (((Primrec.succ.comp .fst).pair (.const c)).pair
        (Primrec.succ.comp .snd)))
      .snd (.mk (Primrec.succ.comp (Primrec.snd.comp .fst))))
  have hh : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => advance c p.1 p.2) :=
    .mk (ha.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
  exact (Primrec.nat_rec' .id (.const 0) hh).to_comp

theorem position_mono (c : Code) : Monotone (position c) :=
  monotone_nat_of_le_succ fun n => by
    rw [position_step]
    cases Code.evaln .. with
    | none => exact le_rfl
    | some _ => exact Nat.le_succ _

private theorem fallback_pos (c : Code) (n : ℕ)
    (h : Code.evaln n c (position c n) = none) : position c n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [position_step] at h ⊢
    cases e : Code.evaln (n + 1) c (position c n + 1) with
    | some _ =>
      rw [e, Option.elim_some, e] at h
      contradiction
    | none =>
      rw [e, Option.elim_none] at h
      apply ih
      cases e' : Code.evaln n c (position c n) with
      | none => rfl
      | some _ =>
        have := Code.evaln_mono (k₂ := n + 1) (Nat.le_succ n) e'
        rw [h] at this
        contradiction

theorem position_le (c : Code) (n : ℕ) : position c n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [position_step]
    cases Code.evaln .. with
    | none => exact Nat.le_succ_of_le ih
    | some _ => exact Nat.succ_le_succ ih

private theorem surj {c : Code} {f : ℕ → ℕ} (hf : Code.eval c = f) :
    Function.Surjective (position c) := by
  intro i
  induction i with
  | zero => exact ⟨0, rfl⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    by_contra h
    have stay (m : ℕ) (hm : n ≤ m) : position c m = i := by
      induction m, hm using Nat.le_induction with
      | base => exact hn
      | succ m _ ih =>
        have avoid : position c (m + 1) ≠ i + 1 := fun e => h ⟨_, e⟩
        rw [position_step, ih] at avoid ⊢
        revert avoid
        cases Code.evaln .. with
        | none => exact fun _ => rfl
        | some _ => exact fun e => (e rfl).elim
    have : f (i + 1) ∈ Code.eval c (i + 1) := by rw [hf]; simp
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp this
    let m := max n k
    have e : Code.evaln (m + 1) c (i + 1) = some (f (i + 1)) :=
      Code.evaln_mono (Nat.le_succ_of_le (le_max_right ..)) hk
    exact h ⟨m + 1, by rw [position_step, stay _ (le_max_left ..), e]; rfl⟩

private theorem paced {c : Code} {f : ℕ → ℕ} (hf : Code.eval c = f)
    (channel : Bool) {a : ℕ → ℚ} (h : ∀ n, select channel (f n) = a n) :
    FastSeq (a ∘ position c) := by
  refine ⟨.paced ⟨a 0, c, some channel⟩, funext fun n => ?_⟩
  change (Code.evaln n c (position c n)).elim (a 0) (select channel) = a _
  cases e : Code.evaln n c (position c n) with
  | none => exact congrArg a (fallback_pos c n e).symm
  | some v =>
    have := Code.evaln_sound e
    rw [hf] at this
    simp at this
    subst v
    exact h _

/-- After a common computable slowdown, a pair of computably presented
sequences are available as fast sequences. -/
theorem slowdown {a b : ℕ → ℚ} (ha : Presented a) (hb : Presented b) :
    ∃ f : ℕ → ℕ, Computable f ∧ Monotone f ∧ Function.Surjective f ∧
      FastSeq (a ∘ f) ∧ FastSeq (b ∘ f) := by
  obtain ⟨p, hp, hpa⟩ := packed ha
  obtain ⟨q, hq, hqb⟩ := packed hb
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp
    (Primrec₂.natPair.to_comp.comp hp hq).partrec)
  exact ⟨_, position_computable c, position_mono c, surj hc,
    paced hc false (fun n => by simp [select, hpa]),
    paced hc true (fun n => by simp [select, hqb])⟩

end FastSeq

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

module

public import Mathlib.Order.Filter.Tendsto
public import Mathlib.Data.Nat.Size
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Space-bounded and parallel computation

Definitions common to the encounter arguments; cf. the "precision and cost"
conventions in Paper I (§ on the programmable encounter), Paper III,
and Paper II (§30).

* `OAI.MathematicalPhysics.NewtonianGravity.NC.Runs m C f`: computes the binary answer `f` uniformly in context `C`
  (size and input word), on any specified filter of valid instances. Two modes
  of resource bound:
  * `.nc`: circuits (poly size, polylog depth). We require a particularly
    simple form of uniformity — arithmetic terms for the wire indices.
  * `.rate r`: a single deterministic machine with bit space of rate at most
    `max r 0` relative to the size (usually log L). By counting configurations
    this also bounds log-step rate. Registers of binary bits (stacks); random
    bit access to input.
* The convention is closure-friendly: an answer is specified as an actual
  bit string (not a relation that may allow inconsistent reads); it and the
  input are polynomial length. Concrete strings are natural numbers (bits
  beyond the representation are zero); other types use binary `Encode`.

See the rest of this directory for closure properties and machine lemmas.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter

variable {α β γ : Type*}

/-! ### Binary encoding -/

/-- Assemble low-order bits. -/
def bits (w : ℕ) (f : ℕ → Bool) : ℕ := Nat.ofBits (n := w) fun i => f i.val

theorem testBit_bits (w : ℕ) (f : ℕ → Bool) (i : ℕ) :
    (bits w f).testBit i = if i < w then f i else false := by
  simp only [bits, Nat.testBit_ofBits, dite_eq_ite]

theorem size_bits (w : ℕ) (f : ℕ → Bool) : (bits w f).size ≤ w :=
  Nat.size_le.mpr (Nat.ofBits_lt_two_pow _)

theorem testBit_of_size_le {w i : ℕ} (h : w.size ≤ i) : w.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.size_le.mp h)

/-- Use opacity here to keep definitional equality cheap with tuple nesting. -/
opaque weaveFn : {w : ℕ → ℕ → ℕ // ∀ x y, w x y =
  bits (2 * max x.size y.size) fun i =>
    if i % 2 = 0 then x.testBit (i/2) else y.testBit (i/2)} :=
  ⟨fun x y => bits (2 * max x.size y.size) fun i =>
    if i % 2 = 0 then x.testBit (i/2) else y.testBit (i/2), fun _ _ => rfl⟩

/-- Binary interleaving (first word at even addresses). -/
def weave : ℕ → ℕ → ℕ := weaveFn.val

theorem weave_def (x y : ℕ) : weave x y =
    bits (2 * max x.size y.size) fun i =>
      if i % 2 = 0 then x.testBit (i/2) else y.testBit (i/2) :=
  weaveFn.property x y

theorem size_weave (x y : ℕ) : (weave x y).size ≤ 2 * max x.size y.size :=
  (weave_def x y).symm ▸ size_bits _ _

theorem testBit_weave (x y i : ℕ) :
    (weave x y).testBit i = if i % 2 = 0 then x.testBit (i/2) else y.testBit (i/2) := by
  rw [weave_def, testBit_bits]
  split
  · rfl
  split <;> exact (testBit_of_size_le (by omega)).symm

theorem testBit_weave_left (x y i : ℕ) : (weave x y).testBit (2*i) = x.testBit i := by
  rw [testBit_weave, ite_eq_left (by omega), show 2*i/2 = i by omega]

theorem testBit_weave_right (x y i : ℕ) : (weave x y).testBit (2*i+1) = y.testBit i := by
  rw [testBit_weave, ite_eq_right (by omega), show (2*i+1)/2 = i by omega]

theorem weave_inj {x y x' y' : ℕ} (h : weave x y = weave x' y') : x = x' ∧ y = y' := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  · rw [← testBit_weave_left x y, h, testBit_weave_left]
  · rw [← testBit_weave_right x y, h, testBit_weave_right]

/-- Payloads in fields of width `x.size + 1`. -/
def payload : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ (x.size + 1) * payload xs + x

/-- Delimiters marking the high bit of each field. -/
def marks : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ (x.size + 1) * marks xs + 2 ^ x.size

def packList (l : List ℕ) : ℕ := weave (payload l) (marks l)

theorem testBit_marks_low {x : ℕ} (xs : List ℕ) {j : ℕ} (hj : j ≤ x.size) :
    (marks (x :: xs)).testBit j = decide (j = x.size) := by
  have hpow : 2 ^ x.size < 2 ^ (x.size + 1) :=
    Nat.size_le.mp (le_of_eq Nat.size_pow)
  rw [marks, Nat.testBit_two_pow_mul_add _ hpow, ite_eq_left (Nat.lt_succ_of_le hj),
    Nat.testBit_two_pow]
  simp only [eq_comm]

private theorem marks_ne {x : ℕ} (xs : List ℕ) : marks (x :: xs) ≠ marks [] :=
  Nat.ne_zero_of_lt (Nat.add_pos_right _ (Nat.two_pow_pos _))

theorem packList_injective : Function.Injective packList := by
  intro xs ys h
  obtain ⟨hp, hm⟩ := weave_inj h
  clear h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (marks_ne ys hm.symm)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (marks_ne xs hm)
    | cons y ys =>
      have hs : x.size = y.size := by
        let t := min x.size y.size
        have hh := congrArg (fun v => v.testBit t) hm
        rw [testBit_marks_low _ (min_le_left ..), testBit_marks_low _ (min_le_right ..),
          decide_eq_decide] at hh
        omega
      rw [payload, payload, hs] at hp
      let q := 2 ^ (y.size + 1)
      have hx : x < q := Nat.size_le.mp (hs ▸ Nat.le_succ _)
      have hy : y < q := Nat.size_le.mp (Nat.le_succ _)
      have he : x = y := by
        have hh := congrArg (· % q) hp
        simpa only [show 2 ^ (y.size + 1) = q from rfl, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] using hh
      subst x
      rw [marks, marks] at hm
      have hq : 0 < q := Nat.two_pow_pos _
      exact congrArg (y :: ·) (ih (Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel hp))
        (Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel hm)))

/-- A binary injection. -/
class Encode (α : Type*) where
  code : α → ℕ
  inj : Function.Injective code

export Encode (code)

instance : Encode ℕ := ⟨id, Function.injective_id⟩

instance : Encode Bool := ⟨Bool.toNat, by intro x y; cases x <;> cases y <;> decide⟩

open Classical in
instance : Encode Prop where
  code p := code (decide p)
  inj _ _ h := propext (decide_eq_decide.mp (Encode.inj h))

instance : Encode ℤ where
  code
    | .ofNat n => 2*n
    | .negSucc n => 2*n+1
  inj := by
    rintro (_|_) (_|_) h
    all_goals dsimp only at h
    · exact congrArg Int.ofNat (by omega)
    · omega
    · omega
    · exact congrArg Int.negSucc (by omega)

instance {n : ℕ} : Encode (Fin n) := ⟨Fin.val, fun _ _ => Fin.ext⟩

instance : Encode Unit := ⟨fun _ => 0, fun _ _ _ => rfl⟩

instance [Encode α] [Encode β] : Encode (α × β) where
  code p := weave (code p.1) (code p.2)
  inj _ _ h := Prod.ext (Encode.inj (weave_inj h).1) (Encode.inj (weave_inj h).2)

instance [Encode α] : Encode (List α) where
  code l := packList (l.map code)
  inj := packList_injective.comp (List.map_injective_iff.mpr Encode.inj)

instance [Encode α] : Encode (Option α) where
  code
    | none => 0
    | some x => code x + 1
  inj := by
    rintro (_|_) (_|_) h
    · rfl
    · contradiction
    · contradiction
    · exact congrArg _ (Encode.inj (Nat.succ.inj h))

instance [Encode α] [Encode β] : Encode (Sum α β) where
  code
    | .inl a => 2*code a
    | .inr b => 2*code b + 1
  inj := by
    rintro (_|_) (_|_) h
    all_goals dsimp only at h
    · exact congrArg _ (Encode.inj (by omega))
    · omega
    · omega
    · exact congrArg _ (Encode.inj (by omega))

instance [Encode α] {p : α → Prop} : Encode {x // p x} :=
  ⟨fun x => code x.val, Encode.inj.comp Subtype.val_injective⟩

/-! ### Contexts -/

/-- Polynomial growth of `f` in size `n` (both natural-valued). -/
def IsPoly (l : Filter α) (n f : α → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ a in l, f a ≤ (n a + 2)^k

theorem IsPoly.pull {l : Filter α} {n f} (h : IsPoly l n f) {l' : Filter β} {p : β → α}
    (hp : Tendsto p l' l) : IsPoly l' (fun x => n (p x)) (fun x => f (p x)) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hp.eventually hk⟩

theorem IsPoly.filter_mono {l l' : Filter α} {n f} (h : IsPoly l n f) (hl : l' ≤ l) :
    IsPoly l' n f := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, hk.filter_mono hl⟩

namespace IsPoly

variable {l : Filter α} {n f g : α → ℕ}

theorem self : IsPoly l n n :=
  ⟨1, Eventually.of_forall fun _ => (Nat.le_add_right _ _).trans_eq (Nat.pow_one _).symm⟩

theorem const (k : ℕ) : IsPoly l n (fun _ => k) :=
  ⟨k.size, Eventually.of_forall fun _ =>
    (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_left (Nat.le_add_left ..) _)⟩

theorem mono (h : IsPoly l n f) (hle : ∀ᶠ a in l, g a ≤ f a) : IsPoly l n g := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, (hle.and hk).mono fun _ h => h.1.trans h.2⟩

theorem congr (h : IsPoly l n f) (he : f =ᶠ[l] g) : IsPoly l n g :=
  h.mono (he.mono fun _ e => le_of_eq e.symm)

theorem mul (hf : IsPoly l n f) (hg : IsPoly l n g) :
    IsPoly l n (fun a => f a * g a) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  exact ⟨i+j, (hi.and hj).mono fun _ h => (Nat.mul_le_mul h.1 h.2).trans_eq (Nat.pow_add ..).symm⟩

theorem max (hf : IsPoly l n f) (hg : IsPoly l n g) :
    IsPoly l n (fun a => max (f a) (g a)) := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨i+j, (hi.and hj).mono fun _ h => ?_⟩
  exact max_le (h.1.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right ..)))
    (h.2.trans (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..)))

theorem add (hf : IsPoly l n f) (hg : IsPoly l n g) :
    IsPoly l n (fun a => f a + g a) := by
  refine ((const 2).mul (hf.max hg)).mono (Eventually.of_forall fun a => ?_)
  omega

theorem pow (hf : IsPoly l n f) (k : ℕ) : IsPoly l n (fun a => f a ^ k) := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨i*k, hi.mono fun _ h => (Nat.pow_le_pow_left h k).trans_eq (Nat.pow_mul ..).symm⟩

theorem trans (hf : IsPoly l n f) (hg : IsPoly l f g) : IsPoly l n g := by
  obtain ⟨i, hi⟩ := hg
  exact ((hf.add (const 2)).pow i).mono hi

end IsPoly

/-- Space rate. Along unbounded sizes, allows an additive `o(n)` term; we phrase
it with additive constants so bounded sizes cause no special case. -/
def RateBound (l : Filter α) (n : α → ℕ) (r : ℝ) (f : α → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, ∀ᶠ a in l, (f a : ℝ) ≤ (r + ε) * n a + k

/-- Family of problem instances; correctness is required eventually on `l`.
Use `l = ⊤` to require correctness everywhere. -/
structure Ctx (α : Type*) where
  /-- Size parameter given to the program. -/
  n : α → ℕ
  l : Filter α
  /-- Operands, packed. -/
  inp : α → ℕ
  small : IsPoly l n (fun a => (inp a).size)

namespace Ctx
variable (C : Ctx α)

abbrev Poly : (α → ℕ) → Prop := IsPoly C.l C.n

abbrev Small [Encode β] (x : α → β) : Prop :=
  C.Poly (fun a => (code (x a)).size)

/-- Pull back along a map of instances. -/
def pull (p : β → α) : Ctx β where
  n b := C.n (p b)
  l := comap p C.l
  inp b := C.inp (p b)
  small := C.small.pull tendsto_comap

/-- Restrict the valid inputs. -/
def on (s : Set α) : Ctx α where
  n := C.n
  l := C.l ⊓ principal s
  inp := C.inp
  small := C.small.filter_mono inf_le_left

/-- Additional read-only operand. -/
def more [Encode β] (x : α → β) (h : C.Small x) : Ctx α where
  n := C.n
  l := C.l
  inp a := weave (C.inp a) (code (x a))
  small := ((IsPoly.const 2).mul (C.small.max h)).mono
    (Eventually.of_forall fun _ => size_weave ..)

/-- No operands. -/
def blank (n : α → ℕ) (l : Filter α) : Ctx α where
  n := n
  l := l
  inp _ := 0
  small := IsPoly.const _

end Ctx

/-! ### Uniform circuits -/

/-- Simple indexing functions of (`n`, layer, gate-index).
All operations preserve polynomial magnitude; `cut` gives a power of two
when the exponent is below an available bit length. -/
inductive Quick : (ℕ → ℕ → ℕ → ℕ) → Prop where
  | n : Quick fun n _ _ => n
  | i : Quick fun _ i _ => i
  | j : Quick fun _ _ j => j
  | const (k : ℕ) : Quick fun _ _ _ => k
  | add {f g} : Quick f → Quick g → Quick fun n i j => f n i j + g n i j
  | sub {f g} : Quick f → Quick g → Quick fun n i j => f n i j - g n i j
  | mul {f g} : Quick f → Quick g → Quick fun n i j => f n i j * g n i j
  | div {f g} : Quick f → Quick g → Quick fun n i j => f n i j / g n i j
  | size {f} : Quick f → Quick fun n i j => (f n i j).size
  | cut {f g} : Quick f → Quick g →
      Quick fun n i j => if f n i j < (g n i j).size then 2 ^ (f n i j) else 0

/-- A layered circuit; initial wires contain input bits. Out-of-range wires read
as zero. A gate is blank (`op = 0`), copy-left (`op = 1`), or NAND. -/
structure Circuit where
  width : ℕ
  depth : ℕ
  left : ℕ → ℕ → ℕ
  right : ℕ → ℕ → ℕ
  op : ℕ → ℕ → ℕ

def Circuit.gate (op : ℕ) (a b : Bool) : Bool :=
  if op = 0 then false else if op = 1 then a else !(a && b)

def Circuit.eval (c : Circuit) (x : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, j => if j < c.width then x j else false
  | d+1, j =>
    if j < c.width then
      gate (c.op d j) (c.eval x d (c.left d j)) (c.eval x d (c.right d j))
    else false

def Circuit.run (c : Circuit) (x : ℕ → Bool) : ℕ → Bool :=
  c.eval x c.depth

/-- A particular strong uniformity convention; in particular gate
descriptions can be generated in polylogarithmic space. Width is
polynomial since the indexing function is `Quick`. -/
structure Uniform (F : ℕ → Circuit) : Prop where
  width : Quick fun n _ _ => (F n).width
  depth : Quick fun n _ _ => (F n).depth
  left : Quick fun n => (F n).left
  right : Quick fun n => (F n).right
  op : Quick fun n => (F n).op
  shallow : IsPoly ⊤ Nat.size (fun n => (F n).depth)

/-! ### Space model -/

inductive Instr (R P : Type) where
  | push (r : R) (bit : Bool) (next : P)
  | pop (r : R) (next : Bool → P)
  | zero (r : R) (yes no : P)
  | copy (dst src : R) (next : P)
  | clear (r : R) (next : P)
  | ask (addr : R) (next : Bool → P)
  | halt (result : Bool)

/-- A fixed deterministic bit machine.

Registers are stacks of bits (a bottom marker is implicit), also usable
as binary addresses. We count bit lengths; a bulk instruction like
`copy` could be performed by a scan without affecting asymptotic rates.
The three input registers receive the size, output address and (for universal
machines) program index, respectively.
-/
structure Machine where
  Reg : Type
  PC : Type
  [regFintype : Fintype Reg]
  [pcFintype : Fintype PC]
  input : Fin 3 ↪ Reg
  start : PC
  instr : PC → Instr Reg PC

attribute [instance] Machine.regFintype Machine.pcFintype

section
variable {R P : Type}

def Instr.reads (s : Set ℕ) (v : R → ℕ) : Instr R P → Prop
  | .ask r _ => v r ∈ s
  | _ => True

open Classical in
def Instr.step (O : ℕ → Bool) (v : R → ℕ) : Instr R P → Bool ⊕ (P × (R → ℕ))
  | .push r b p => .inr (p, Function.update v r (2 * v r + b.toNat))
  | .pop r k => .inr (k ((v r).testBit 0), Function.update v r (v r / 2))
  | .zero r p q => .inr ((if v r = 0 then p else q), v)
  | .copy r t p => .inr (p, Function.update v r (v t))
  | .clear r p => .inr (p, Function.update v r 0)
  | .ask r k => .inr (k (O (v r)), v)
  | .halt b => .inl b

def bitSpace [Fintype R] (v : R → ℕ) := ∑ r, (v r).size

end

namespace Machine
variable (M : Machine)

abbrev Config := M.PC × (M.Reg → ℕ)

def step (O : ℕ → Bool) (x : M.Config) : Bool ⊕ M.Config :=
  Instr.step O x.2 (M.instr x.1)

/-- Space bound and restriction on permitted input reads. -/
def OK (space : ℕ) (s : Set ℕ) (x : M.Config) : Prop :=
  bitSpace x.2 ≤ space ∧ Instr.reads s x.2 (M.instr x.1)

/-- Halts with the given space bound; also records permitted reads `s`. -/
inductive Halts (O : ℕ → Bool) (space : ℕ) (s : Set ℕ) : M.Config → Bool → Prop
  | done {x b} : M.OK space s x → M.step O x = .inl b → Halts O space s x b
  | next {x y b} : M.OK space s x → M.step O x = .inr y →
      Halts O space s y b → Halts O space s x b

open Classical in
def init (n addr prog : ℕ) : M.Config :=
  (M.start, fun r =>
    if r = M.input 0 then n else if r = M.input 1 then addr
    else if r = M.input 2 then prog else 0)

end Machine

/-! ### Resource predicates -/

inductive Mode
  | nc
  | rate (r : ℝ)

/-- The underlying computational predicate on bit strings. Irreducible for performance;
use `rw [Runs, Computes]` to inspect the algorithm. -/
@[irreducible]
def Computes (m : Mode) (C : Ctx α) (w : α → ℕ) : Prop :=
  match m with
  | .nc =>
    ∃ F : ℕ → Circuit, Uniform F ∧
      ∀ᶠ a in C.l, (F (C.n a)).run (C.inp a).testBit = (w a).testBit
  | .rate r =>
    ∃ (M : Machine) (k j : ℕ) (cost : α → ℕ),
      RateBound C.l C.n (max 0 r) cost ∧
      ∀ᶠ a in C.l,
        (w a).size ≤ (C.n a + 2)^k ∧
        ∀ i, i < (C.n a + 2)^k →
          M.Halts (C.inp a).testBit (cost a) (Set.Iio ((C.n a + 2)^j))
            (M.init (C.n a) i 0) ((w a).testBit i)

/-- The encoded answer can be computed within the given resource bound
on all sufficiently valid inputs (`C.l`). Implies `C.Small f`, i.e.
polynomial bit length. -/
def Runs (m : Mode) (C : Ctx α) [Encode β] (f : α → β) : Prop :=
  Computes m C (fun a => code (f a))

/-- The context `D` extends `C` along `p`: same size and access to all
earlier operands, possibly with new operands. Computability is preserved,
see `Runs.lift`. -/
structure Ext (C : Ctx α) (D : Ctx β) (p : β → α) : Prop where
  n : ∀ b, C.n (p b) = D.n b
  tendsto : Tendsto p D.l C.l
  inp : Runs .nc D (fun b => C.inp (p b))

end OAI.MathematicalPhysics.NewtonianGravity.NC

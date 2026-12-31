module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
import OAI.MathematicalPhysics.NewtonianGravity.NC.RAM.Light

/-!
# A universal machine

There is a fixed machine simulating all machines with linear space
overhead; the additive constant may depend on the machine being simulated.
The simulator can use an arbitrary input oracle and still respects the
set of permitted reads.

* Tables: stacks of register values, linear in *total* bit space + register
  count.
* Fetch: represent each possible instruction in a common format, allowing
  us to interpret it with just numerical computations and at most one
  oracle read.
* Step: interpret a program up to and including its final halt instruction.
* Compile: use the light-register calculus to obtain the machine.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC

open Filter RAM Fintype

namespace Interpreter

universe u
variable {α : Type u} {E : Env α}

/-! ### Tables -/

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => cell (f n) (pack f n)

theorem size_pack (f : ℕ → ℕ) (n) :
    (pack f n).size ≤ 2 * (∑ i ∈ Finset.range n, (f i).size) + n := by
  induction n with
  | zero => rw [pack, Nat.size_zero]; exact Nat.zero_le _
  | succ n ih =>
    rw [pack, Finset.sum_range_succ]
    exact (size_cell ..).trans (by omega)

theorem pack_congr {f g n} (h : ∀ i, i < n → f i = g i) : pack f n = pack g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, pack, h n (Nat.lt_succ_self _), ih (fun _ hi => h _ (Nat.lt_succ_of_lt hi))]

theorem pack_mono (f) : Monotone (pack f) :=
  monotone_nat_of_le_succ (fun n => by
    rw [pack]
    exact (rest_cell ..).symm.trans_le (rest_le _))

def get (n t i : ℕ) : ℕ := front (rest^[n - (i+1)] t)

theorem get_pack (f) {i n} (h : i < n) : get n (pack f n) i = f i := by
  unfold get
  induction n with
  | zero => cases h
  | succ n ih =>
    rw [pack]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h|rfl
    · rw [Nat.succ_sub h, Function.iterate_succ_apply, rest_cell, ih h]
    · rw [Nat.sub_self, Function.iterate_zero_apply, front_cell]

theorem pack_light {f : α → ℕ → ℕ} {n} (hn : Light E n)
    (s : Small E (fun a => pack (f a) (n a)))
    (h : ∀ {δ : Type u} {F : Env δ} {p}, Extends E F p →
      ∀ {i}, Light F i → Light F (fun a => f (p a) (i a))) :
    Light E (fun a => pack (f a) (n a)) := by
  apply Can.iterate (fun a => pack (f a)) hn (Width.of_bound s
    (Eventually.of_forall fun _ _ hi => Nat.size_le_size (pack_mono _ hi))) Can.zero
  intro _ _ _ e _ hi _ hx
  simp only [pack]
  exact (h e hi).cell hx

theorem drop_le (x i : ℕ) : rest^[i] x ≤ x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (rest_le _).trans ih

theorem get_light {n t i} (hn : Light E n) (ht : Light E t) (hi : Light E i) :
    Light E (fun a => get (n a) (t a) (i a)) := by
  refine (Can.iterate (fun a i => rest^[i] (t a)) (hn.sub hi.inc)
    (Width.of_bound ht.small (Eventually.of_forall fun _ _ _ =>
      Nat.size_le_size (drop_le ..))) ht ?_).front
  intro _ _ _ _ _ _ _ hx
  simp only [Function.iterate_succ_apply']
  exact hx.rest

variable {R : Type} [Fintype R]

def ix (r : R) : ℕ := (equivFin R r).val

theorem ix_lt (r : R) : ix r < card R := (equivFin R r).isLt

theorem ix_eq {r s : R} : ix r = ix s ↔ r = s :=
  (Fin.val_injective.comp (equivFin R).injective).eq_iff

theorem ix_surj {i} (h : i < card R) : ∃ r : R, ix r = i :=
  ⟨(equivFin R).symm ⟨i, h⟩, congrArg Fin.val ((equivFin R).apply_symm_apply _)⟩

def fields (v : R → ℕ) (i : ℕ) : ℕ :=
  if h : i < card R then v ((equivFin R).symm ⟨i, h⟩) else 0

theorem fields_ix (v : R → ℕ) (r : R) : fields v (ix r) = v r := by
  rw [fields, dite_eq_left (ix_lt _)]
  exact congrArg v ((equivFin R).symm_apply_apply _)

def table (v : R → ℕ) := pack (fields v) (card R)

theorem pack_table {f} {v : R → ℕ} (h : ∀ r, f (ix r) = v r) :
    pack f (card R) = table v := by
  apply pack_congr
  intro i hi
  obtain ⟨r, rfl⟩ := ix_surj hi
  rw [h, fields_ix]

theorem get_table (v : R → ℕ) (r : R) : get (card R) (table v) (ix r) = v r := by
  rw [table, get_pack _ (ix_lt _), fields_ix]

theorem size_table (v : R → ℕ) : (table v).size ≤ 2 * bitSpace v + card R := by
  have h : bitSpace v = ∑ i ∈ Finset.range (card R), (fields v i).size := by
    apply Finset.sum_bij (fun r _ => ix r)
      (fun _ _ => Finset.mem_range.mpr (ix_lt _)) (fun _ _ _ _ => ix_eq.mp)
    · intro i hi
      obtain ⟨r, rfl⟩ := ix_surj (Finset.mem_range.mp hi)
      exact ⟨r, Finset.mem_univ _, rfl⟩
    · intro r _
      rw [fields_ix]
  rw [h]
  exact size_pack ..

def write (n t d y : ℕ) : ℕ :=
  pack (fun i => if i = d then y else get n t i) n

open Classical in
theorem write_ix (v : R → ℕ) (r : R) (y) :
    write (card R) (table v) (ix r) y = table (Function.update v r y) := by
  apply pack_table
  intro s
  rw [Function.update_apply, get_table]
  simp only [ix_eq]

theorem write_end (v : R → ℕ) (y) :
    write (card R) (table v) (card R) y = table v :=
  pack_table (fun _ => (ite_eq_right (ix_lt _).ne).trans (get_table ..))

theorem write_light {n t d y} (hn : Light E n) (ht : Light E t)
    (hd : Light E d) (hy : Light E y)
    (s : Small E (fun a => write (n a) (t a) (d a) (y a))) :
    Light E (fun a => write (n a) (t a) (d a) (y a)) :=
  pack_light hn s (fun e _ hi =>
    (hi.eq (hd.lift e)).ite (hy.lift e) (get_light (hn.lift e) (ht.lift e) hi))

/-! ### Uniform instruction format

Fetch one source register, specify one update (unused for an out-of-range
destination), choose between two next PCs, or halt.
-/

structure Op where
  tag : ℕ
  src : ℕ
  dst : ℕ
  lit : ℕ
  yes : ℕ
  no : ℕ

variable {P : Type} [Fintype P]

def assemble : Instr R P → Op
  | .push r b p => ⟨0, ix r, ix r, b.toNat, ix p, ix p⟩
  | .pop r k => ⟨1, ix r, ix r, 0, ix (k true), ix (k false)⟩
  | .copy r s p => ⟨2, ix s, ix r, 0, ix p, ix p⟩
  | .clear r p => ⟨3, 0, ix r, 0, ix p, ix p⟩
  | .zero r p q => ⟨4, ix r, card R, 0, ix p, ix q⟩
  | .ask r k => ⟨5, ix r, card R, 0, ix (k true), ix (k false)⟩
  | .halt b => ⟨6, 0, card R, b.toNat, 0, 0⟩

/-- Keep 0,1 as final states; a higher value encodes PC and register table. -/
def state (pc t : ℕ) := cell pc t + 2

def represent (x : P × (R → ℕ)) := state (ix x.1) (table x.2)

namespace Op

def encode (o : Op) := cell o.tag (cell o.src (cell o.dst (cell o.lit (cell o.yes o.no))))

def decode (i : ℕ) : Op :=
  let a := rest i
  let b := rest a
  let c := rest b
  let d := rest c
  ⟨front i, front a, front b, front c, front d, rest d⟩

theorem decode_encode (o : Op) : decode o.encode = o := by
  simp only [decode, encode, front_cell, rest_cell]

def arg (o : Op) (n t : ℕ) := get n t o.src

/-- Next table. For the halt instruction, this will just retain the old table. -/
def written (o : Op) (n t : ℕ) :=
  let x := o.arg n t
  write n t o.dst
    (if o.tag = 0 then 2*x + o.lit else if o.tag = 1 then x/2 else if o.tag = 2 then x else 0)

def test (o : Op) (O : Bits) (x : ℕ) :=
  if o.tag = 5 then O x else if o.tag = 4 then decide (x = 0) else x.testBit 0

def run (o : Op) (O : Bits) (n t : ℕ) :=
  if o.tag = 6 then o.lit
  else state (if o.test O (o.arg n t) then o.yes else o.no) (o.written n t)

def reads (o : Op) (s : Set ℕ) (n t : ℕ) := o.tag = 5 → o.arg n t ∈ s

variable (i : Instr R P) (O : Bits) (v : R → ℕ)

theorem reads_assemble {s} (h : i.reads s v) :
    (assemble i).reads s (card R) (table v) := by
  cases i <;> intro htag <;> cases htag
  simp only [arg, assemble, get_table]
  exact h

theorem written_assemble :
    (assemble i).written (card R) (table v) =
      table ((i.step O v).elim (fun _ => v) Prod.snd) := by
  cases i <;>
    simp only [written, arg, assemble, get_table, Instr.step, Sum.elim_inl, Sum.elim_inr] <;>
    first | exact write_ix .. | exact write_end ..

theorem run_assemble :
    (assemble i).run O (card R) (table v) =
      (i.step O v).elim Bool.toNat represent := by
  rw [run, written_assemble _ O]
  cases i <;>
    simp only [test, arg, assemble, get_table, Instr.step, Sum.elim_inl, Sum.elim_inr,
      represent, Nat.reduceEqDiff, decide_eq_true_eq, ↓reduceIte, ite_self]
  case pop r k => cases (v r).testBit 0 <;> rfl
  case zero => split <;> rfl
  case ask r k => cases O (v r) <;> rfl

theorem test_light {o : α → Op} (htag : Light E (fun a => (o a).tag)) {x} (hx : Light E x)
    (hr : ∀ᶠ a in E.l, (o a).tag = 5 → x a ∈ E.reads a) :
    Light E (fun a => flag ((o a).test (E.o a) (x a) = true)) := by
  apply (htag.eq (Can.const 5)).cases
  · apply ((hx.on _).ask (E.eventually_on.mpr hr)).isTrue.flag_congr
    exact E.mem_on.mono fun _ h => by rw [test, ite_eq_left (show (o _).tag = 5 from h)]; rfl
  · apply (((htag.eq (Can.const 4)).ite hx.isZero hx.low.isTrue).on _).congr
    refine E.mem_on.mono fun _ h => ?_
    dsimp only
    rw [test, ite_eq_right h]
    split
    · rw [decide_eq_true_eq]
    · rfl

theorem run_light {k n t} (hk : Light E k) (hn : Light E n) (ht : Light E t)
    (hr : ∀ᶠ a in E.l, (decode (k a)).reads (E.reads a) (n a) (t a))
    (sw : Small E (fun a => (decode (k a)).written (n a) (t a))) :
    Light E (fun a => (decode (k a)).run (E.o a) (n a) (t a)) := by
  let o a := decode (k a)
  have tag' : Light E (fun a => (o a).tag) := hk.front
  have lit' : Light E (fun a => (o a).lit) := hk.rest.rest.rest.front
  have x : Light E (fun a => (o a).arg (n a) (t a)) := get_light hn ht hk.rest.front
  have w : Light E (fun a => (o a).written (n a) (t a)) :=
    write_light hn ht hk.rest.rest.front
      (tag'.isZero.ite (((Can.const 2).mul x).add lit')
        ((tag'.eq (Can.const 1)).ite x.half ((tag'.eq (Can.const 2)).ite x Can.zero))) sw
  have last := hk.rest.rest.rest.rest
  have pc := (test_light tag' x hr).ite last.front last.rest
  exact (tag'.eq (Can.const 6)).ite lit' ((pc.cell w).add (Can.const 2))

end Op

/-! ### Interpreting a machine -/

variable (M : Machine)

def rom := table fun p => (assemble (M.instr p)).encode

def fetch (z : ℕ) :=
  Op.decode (get (card M.PC) (rom M) (front (z - 2)))

def regs (z : ℕ) := rest (z - 2)

def step (O : Bits) (z : ℕ) :=
  (fetch M z).run O (card M.Reg) (regs z)

def limit (w : ℕ) := 2*w + card M.Reg

def ok (w : ℕ) (s : Set ℕ) (z : ℕ) :=
  (fetch M z).reads s (card M.Reg) (regs z) ∧
  ((fetch M z).written (card M.Reg) (regs z)).size ≤ limit M w

variable {M}

theorem fetch_repr (x : M.Config) :
    fetch M (represent x) = assemble (M.instr x.1) := by
  rw [fetch, represent, state, Nat.add_sub_cancel, front_cell, rom, get_table, Op.decode_encode]

theorem regs_repr (x : M.Config) :
    regs (represent x) = table x.2 := by
  rw [regs, represent, state, Nat.add_sub_cancel, rest_cell]

theorem step_repr (O) (x : M.Config) :
    step M O (represent x) = (M.step O x).elim Bool.toNat represent := by
  rw [step, fetch_repr, regs_repr, Op.run_assemble]
  rfl

variable {x : M.Config} {w : ℕ}

theorem table_bound {v : M.Reg → ℕ} (h : bitSpace v ≤ w) :
    (table v).size ≤ limit M w :=
  (size_table _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _)

theorem ok_repr {s} (h : M.OK w s x) (O)
    (h' : ∀ y, M.step O x = .inr y → bitSpace y.2 ≤ w) :
    ok M w s (represent x) := by
  rw [ok, fetch_repr, regs_repr, Op.written_assemble _ O, ← Machine.step]
  refine ⟨Op.reads_assemble _ _ h.2, table_bound ?_⟩
  cases e : M.step O x
  · exact h.1
  · exact h' _ e

variable (M)

/-- Program: constants needed arithmetically by the interpreter. -/
def program :=
  cell (card M.Reg) (cell (card M.PC) (cell (rom M) (cell (ix M.start)
    (cell (ix (M.input 0)) (ix (M.input 1))))))

def overhead := card M.Reg + 2 * (card M.PC).size + (program M).size + 4

def scale (w : ℕ) := 2*w + overhead M

theorem scale_pos (w) : 0 < scale M w := by unfold scale overhead; omega
theorem limit_le (w) : limit M w ≤ scale M w := by unfold scale overhead limit; omega

variable {M}

theorem repr_size (h : bitSpace x.2 ≤ w) : (represent x).size ≤ scale M w := by
  have hp := Nat.size_le_size (ix_lt x.1).le
  have ht := table_bound h
  have hc := size_cell (ix x.1) (table x.2)
  unfold limit at ht
  unfold represent state scale overhead
  exact (size_add ..).trans (by have : (2 : ℕ).size = 2 := rfl; omega)

theorem trace {O s b} (h : M.Halts O w s x b) :
    Trace (step M O) (ok M w s) (scale M w) (represent x) b.toNat := by
  induction h with
  | done h e =>
    apply Trace.next (repr_size h.1) (Nat.le_add_left ..)
      (ok_repr h O (fun _ e' => by rw [e] at e'; cases e'))
    rw [step_repr, e, Sum.elim_inl]
    exact .done ((size_bit _).trans (scale_pos ..))
      (Nat.lt_succ_of_le (Bool.toNat_le _))
  | next h e h' ih =>
    apply Trace.next (repr_size h.1) (Nat.le_add_left ..)
      (ok_repr h O (fun _ e' => by rw [e] at e'; cases e'; exact h'.ok.1))
    rw [step_repr, e]
    exact ih

/-! ### Light implementation -/

theorem uncell {f g : α → ℕ} (h : Light E (fun a => cell (f a) (g a))) :
    Light E f ∧ Light E g := by
  simpa only [front_cell, rest_cell] using And.intro h.front h.rest

theorem step_light {m : α → Machine} (hp : Light E (fun a => program (m a)))
    {space : α → ℕ} (hs : Thin E (fun a => limit (m a) (space a)))
    {z} (hz : Light E z) (h : ∀ᶠ a in E.l, ok (m a) (space a) (E.reads a) (z a)) :
    Light E (fun a => step (m a) (E.o a) (z a)) := by
  obtain ⟨hn, hp⟩ := uncell hp
  obtain ⟨hk, hp⟩ := uncell hp
  have c := hz.sub (Can.const 2)
  exact Op.run_light (get_light hk (uncell hp).1 c.front) hn c.rest (h.mono fun _ h => h.1)
    (hs.mono (h.mono fun _ h => h.2))

/-- Initial table. -/
def initial (n i a b j : ℕ) := if j = a then n else if j = b then i else 0

theorem pack_initial (M : Machine) (n i : ℕ) :
    pack (initial n i (ix (M.input 0)) (ix (M.input 1))) (card M.Reg) =
      table (M.init n i 0).2 := by
  classical
  apply pack_table
  intro r
  simp only [initial, ix_eq, Machine.init, ite_self]

theorem init_light {m : α → Machine} (hp : Light E (fun a => program (m a)))
    {n i} (hn : Light E n) (hi : Light E i)
    (s : Small E (fun a => table ((m a).init (n a) (i a) 0).2)) :
    Light E (fun a => represent ((m a).init (n a) (i a) 0)) := by
  obtain ⟨c, hp⟩ := uncell hp
  obtain ⟨d, hp⟩ := uncell (uncell (uncell hp).2).2
  obtain ⟨a, b⟩ := uncell hp
  simp only [represent, state, Machine.init_pc, ← pack_initial]
  simp only [← pack_initial] at s
  exact (d.cell (pack_light c s (fun e _ hj =>
    (hj.eq (a.lift e)).ite (hn.lift e) ((hj.eq (b.lift e)).ite (hi.lift e) Can.zero)))).add
      (Can.const 2)

structure Instance where
  m : Machine
  oracle : Bits
  space : ℕ
  reads : Set ℕ
  n : ℕ
  i : ℕ
  b : Bool
  halts : m.Halts oracle space reads (m.init n i 0) b

theorem input_bound (a : Instance) :
    a.n.size ≤ scale a.m a.space ∧ a.i.size ≤ scale a.m a.space := by
  have h : a.space ≤ scale a.m a.space := by unfold scale; omega
  have h' := a.halts.ok.1.trans h
  have hn := (Machine.reg_size_le _ (a.m.input 0)).trans h'
  have hi := (Machine.reg_size_le _ (a.m.input 1)).trans h'
  rw [Machine.init_reg] at hn hi
  exact ⟨hn, hi⟩

end Interpreter

open Interpreter

/-- There is a universal machine with constant-factor space overhead. -/
public theorem Machine.exists_universal :
    ∃ (U : Machine) (K : ℕ), U.Universal K := by
  let E : Env Instance := RAM.start ⊤ (fun a => scale a.m a.space) (fun _ => scale_pos ..)
    Instance.oracle Instance.reads Instance.n Instance.i (fun a => program a.m)
  have hn : Light E Instance.n :=
    Can.resident .in0 (Thin.scale.mono (Eventually.of_forall fun a => (input_bound a).1))
  have hi : Light E Instance.i :=
    Can.resident .in1 (Thin.scale.mono (Eventually.of_forall fun a => (input_bound a).2))
  have hp : Light E (fun a => program a.m) :=
    Can.resident .in2 (Thin.scale.mono (Eventually.of_forall fun a => by
      change _ ≤ scale _ _
      unfold scale overhead
      omega))
  have hs : Thin E (fun a => limit a.m a.space) :=
    Thin.scale.mono (Eventually.of_forall fun _ => limit_le ..)
  have hx := init_light hp hn hi (hs.mono (Eventually.of_forall fun a =>
    table_bound a.halts.ok.1))
  have h : Light E (fun a => a.b.toNat) := by
    refine Can.trace (step := fun a => Interpreter.step a.m (E.o a))
      (ok := fun a => ok a.m a.space (E.reads a)) hx Thin.scale (fun a => trace a.halts) ?_
    intro _ _ _ e _ hz ho
    simp only [e.reads] at ho
    simp only [e.o]
    exact step_light (hp.lift e) (hs.lift e) hz ho
  obtain ⟨U, k, hU⟩ := h.compileSmall hn.small hi.small hp.small
  refine ⟨U, k*2, fun M => ⟨program M, k*overhead M, ?_⟩⟩
  intro O w s n i b hm
  rw [Nat.mul_assoc, ← Nat.mul_add, ← Nat.zero_add (k * _)]
  exact eventually_top.mp hU ⟨M, O, w, s, n, i, b, hm⟩

end OAI.MathematicalPhysics.NewtonianGravity.NC

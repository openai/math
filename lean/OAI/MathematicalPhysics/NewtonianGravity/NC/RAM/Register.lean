module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Machine
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Assembly language for the machine backend

* Infinite register namespace.
* Commands: blocks of instructions with finite branching. Programs run on the
  actual instruction set from `Machine`, so structured programming amounts
  to static label management.
* Close a program to obtain a machine, restricting to an initial segment
  containing all registers syntactically referenced.
-/

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.RAM

open Filter

/-! ### Memory -/

abbrev Mem := ℕ → ℕ

def put (v : Mem) (r x : ℕ) : Mem := Function.update v r x

variable {v : Mem} {w w' : ℕ}

theorem put_self (v : Mem) (r x : ℕ) : put v r x r = x :=
  Function.update_self ..

theorem put_other {r t x} (h : t ≠ r) : put v r x t = v t :=
  Function.update_of_ne h ..

theorem put_eq {r x} (h : v r = x) : put v r x = v := by
  subst x
  exact Function.update_eq_self ..

theorem put_put (v : Mem) (r x y : ℕ) : put (put v r x) r y = put v r y :=
  Function.update_idem ..

theorem put_comm {r t x y} (h : r ≠ t) : put (put v r x) t y = put (put v t y) r x :=
  Function.update_comm h _ _ _

def Fits (v : Mem) (w : ℕ) : Prop :=
  ∀ s : Finset ℕ, ∑ r ∈ s, (v r).size ≤ w

theorem Fits.mono (h : Fits v w) (hw : w ≤ w') : Fits v w' := fun s => (h s).trans hw

theorem Fits.zero : Fits (fun _ => 0) 0 := by intro s; simp

theorem Fits.put (h : Fits v w) (r x : ℕ) : Fits (RAM.put v r x) (w + x.size) := by
  intro s
  calc
    _ ≤ ∑ t ∈ s, ((v t).size + (if t = r then x.size else 0)) := by
      apply Finset.sum_le_sum
      intro t _
      split
      · subst t; rw [put_self]; exact Nat.le_add_left ..
      · rw [put_other ‹_›, add_zero]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      exact Nat.add_le_add (h s) (by split <;> simp)

/-! ### Blocks -/

abbrev Bits := ℕ → Bool

variable {O : Bits} {s : Set ℕ}

def Move {P : Type} (m : P → Instr ℕ P) (O : Bits) (s : Set ℕ) (w : ℕ)
    (x y : P × Mem) : Prop :=
  Fits x.2 w ∧ (m x.1).reads s x.2 ∧ (m x.1).step O x.2 = .inr y

abbrev Path {P : Type} (m : P → Instr ℕ P) (O : Bits) (s : Set ℕ) (w : ℕ) :=
  Relation.ReflTransGen (Move m O s w)

/-- A command with possible exits indexed by `A`. `code` emits each instruction,
parameterized by the machine label type `P`, the labels assigned to the block
and the continuation labels. -/
structure Cmd (A : Type) where
  L : Type
  [fin : Fintype L]
  start : L
  code : ∀ {P : Type}, (L → P) → (A → P) → (L → Instr ℕ P)

attribute [instance] Cmd.fin

namespace Cmd
variable {A B : Type}

/-- Run of a block, from its start label to an exit, under the given
oracle, permitted reads, and bit space cap (checked at each instruction
of the block, *not* at the exit). -/
def Exec (c : Cmd A) (O : Bits) (s : Set ℕ) (w : ℕ) (u v : Mem) (a : A) : Prop :=
  ∀ ⦃P : Type⦄ (m : P → Instr ℕ P) (f : c.L → P) (k : A → P),
    (∀ l, m (f l) = c.code f k l) →
      Path m O s w (f c.start, u) (k a, v)

variable {c : Cmd A} {u v' : Mem} {a : A}

theorem Exec.mono (h : c.Exec O s w u v a) (hw : w ≤ w') : c.Exec O s w' u v a := by
  intro P m f k hk
  apply Relation.ReflTransGen.mono _ _ _ (h m f k hk)
  exact fun _ _ hm => ⟨hm.1.mono hw, hm.2⟩

def bind [Fintype A] (c : Cmd A) (d : A → Cmd B) : Cmd B where
  L := c.L ⊕ ((a : A) × (d a).L)
  start := .inl c.start
  code f k := Sum.elim
    (c.code (fun l => f (.inl l)) (fun a => f (.inr ⟨a, (d a).start⟩)))
    (fun ⟨a, l⟩ => (d a).code (fun l => f (.inr ⟨a, l⟩)) k l)

theorem Exec.bind [Fintype A] {d : A → Cmd B} {b : B}
    (h : c.Exec O s w u v a) (hd : (d a).Exec O s w v v' b) :
    (c.bind d).Exec O s w u v' b := by
  intro P m f k hk
  exact (h m (fun l => f (.inl l)) (fun x => f (.inr ⟨x, (d x).start⟩))
    (fun l => hk (.inl l))).trans
      (hd m (fun l => f (.inr ⟨a, l⟩)) k (fun l => hk (.inr ⟨a, l⟩)))

def seq (c : Cmd Unit) (d : Cmd A) := c.bind fun _ => d

theorem Exec.seq {c : Cmd Unit} {d : Cmd A}
    (h : c.Exec O s w u v ()) (hd : d.Exec O s w v v' a) :
    (c.seq d).Exec O s w u v' a := h.bind hd

section
variable [Fintype B] {d : B → Cmd (A ⊕ B)} {i j : B}

/-- Tie the continuations on the right to new entries. -/
def loop (d : B → Cmd (A ⊕ B)) (i : B) : Cmd A where
  L := (j : B) × (d j).L
  start := ⟨i, (d i).start⟩
  code f k l := (d l.1).code (fun t => f ⟨l.1, t⟩)
    (Sum.elim k (fun j => f ⟨j, (d j).start⟩)) l.2

theorem loop_done (h : (d i).Exec O s w u v (.inl a)) :
    (loop d i).Exec O s w u v a := by
  intro P m f k hk
  exact h m (fun t => f ⟨i, t⟩) (Sum.elim k (fun j => f ⟨j, (d j).start⟩))
    (fun t => hk ⟨i, t⟩)

theorem loop_next (h : (d i).Exec O s w u v (.inr j))
    (hj : (loop d j).Exec O s w v v' a) :
    (loop d i).Exec O s w u v' a := by
  intro P m f k hk
  exact (h m (fun t => f ⟨i, t⟩) (Sum.elim k (fun j => f ⟨j, (d j).start⟩))
    (fun t => hk ⟨i, t⟩)).trans (hj m f k hk)
end

/-! ### Atomic commands -/

def atom (ins : ∀ {P : Type}, (A → P) → Instr ℕ P) : Cmd A where
  L := Unit
  start := ()
  code _ k _ := ins k

theorem atom_exec {ins : ∀ {P : Type}, (A → P) → Instr ℕ P} (hu : Fits u w)
    (h : ∀ {P : Type} (k : A → P), (ins k).reads s u ∧ (ins k).step O u = .inr (k a, v)) :
    (atom ins).Exec O s w u v a := by
  intro P m f k hk
  apply Relation.ReflTransGen.single
  refine ⟨hu, ?_⟩
  rw [hk]
  exact h k

def jump (a : A) : Cmd A := atom fun k => .zero 0 (k a) (k a)

theorem jump_exec (hu : Fits u w) : (jump a).Exec O s w u u a :=
  atom_exec hu fun _ => ⟨trivial, by rw [Instr.step, ite_self]⟩

def push (r : ℕ) (b : Bool) : Cmd Unit := atom fun k => .push r b (k ())

def pop (r : ℕ) : Cmd Bool := atom fun k => .pop r k

def test (r : ℕ) : Cmd Bool := atom fun k => .zero r (k true) (k false)

def copy (r t : ℕ) : Cmd Unit := atom fun k => .copy r t (k ())

def clear (r : ℕ) : Cmd Unit := atom fun k => .clear r (k ())

def ask (r : ℕ) : Cmd Bool := atom fun k => .ask r k

variable {r t : ℕ} {b : Bool}

private theorem update_eq_put (d : DecidableEq ℕ) (x : ℕ) :
    @Function.update _ (fun _ => ℕ) d u r x = put u r x := by
  unfold put
  congr
  exact Subsingleton.elim ..

theorem push_exec (hu : Fits u w) :
    (push r b).Exec O s w u (put u r (2*u r + b.toNat)) () :=
  atom_exec hu fun _ => ⟨trivial, by rw [Instr.step, update_eq_put]⟩

theorem pop_exec (hu : Fits u w) :
    (pop r).Exec O s w u (put u r (u r / 2)) ((u r).testBit 0) :=
  atom_exec hu fun _ => ⟨trivial, by rw [Instr.step, update_eq_put]⟩

theorem test_exec (hu : Fits u w) :
    (test r).Exec O s w u u (decide (u r = 0)) :=
  atom_exec hu fun _ => ⟨trivial, by rw [Instr.step]; split <;> simp [*]⟩

theorem copy_exec (hu : Fits u w) :
    (copy r t).Exec O s w u (put u r (u t)) () :=
  atom_exec hu fun _ => ⟨trivial, by rw [Instr.step, update_eq_put]⟩

theorem clear_exec (hu : Fits u w) :
    (clear r).Exec O s w u (put u r 0) () :=
  atom_exec hu fun _ => ⟨trivial, by rw [Instr.step, update_eq_put]⟩

theorem ask_exec (hu : Fits u w) (hs : u r ∈ s) :
    (ask r).Exec O s w u u (O (u r)) :=
  atom_exec hu fun _ => ⟨hs, rfl⟩

def map (c : Cmd A) (f : A → B) : Cmd B where
  L := c.L
  start := c.start
  code e k := c.code e (k ∘ f)

theorem Exec.map (h : c.Exec O s w u v a) {f : A → B} :
    (c.map f).Exec O s w u v (f a) := by
  intro P m e k he
  exact h m e (k ∘ f) he

/-- Test zero, clearing afterwards. -/
def take (r : ℕ) : Cmd Bool :=
  (test r).bind (fun b => (clear r).map (fun _ => b))

theorem take_exec (hu : Fits u w) :
    (take r).Exec O s w u (put u r 0) (decide (u r = 0)) :=
  (test_exec hu).bind ((clear_exec hu).map (f := fun _ => _))

theorem take_put {x : ℕ} (hu : Fits (put u r x) w) (h : u r = 0) :
    (take r).Exec O s w (put u r x) u (decide (x = 0)) := by
  simpa only [put_put, put_eq h, put_self] using (take_exec (O := O) (s := s) (r := r) hu)

theorem clear_put {x : ℕ} (hu : Fits (put u r x) w) (h : u r = 0) :
    (clear r).Exec O s w (put u r x) u () := by
  simpa only [put_put, put_eq h] using (clear_exec (O := O) (s := s) (r := r) hu)

end Cmd

/-! ### Finite register file -/

namespace Finite

variable {P : Type}

def high : Instr ℕ P → ℕ
  | .push r _ _ => r
  | .pop r _ => r
  | .zero r _ _ => r
  | .copy r t _ => max r t
  | .clear r _ => r
  | .ask r _ => r
  | .halt _ => 0

def trim {n : ℕ} : (i : Instr ℕ P) → high i < n → Instr (Fin n) P
  | .push r b k, h => .push ⟨r, h⟩ b k
  | .pop r k, h => .pop ⟨r, h⟩ k
  | .zero r k l, h => .zero ⟨r, h⟩ k l
  | .copy r t k, h => .copy ⟨r, (max_lt_iff.mp h).1⟩ ⟨t, (max_lt_iff.mp h).2⟩ k
  | .clear r k, h => .clear ⟨r, h⟩ k
  | .ask r k, h => .ask ⟨r, h⟩ k
  | .halt b, _ => .halt b

def project (n : ℕ) (v : Mem) : Fin n → ℕ := fun i => v i

def restrict (n : ℕ) (x : P × Mem) : P × (Fin n → ℕ) :=
  (x.1, project n x.2)

variable {n : ℕ}

theorem reads (i : Instr ℕ P) (h : high i < n) :
    (trim i h).reads s (project n v) = i.reads s v := by cases i <;> rfl

theorem update_project (d₁ : DecidableEq (Fin n)) (d₂ : DecidableEq ℕ)
    (r : Fin n) (x : ℕ) :
    @Function.update _ (fun _ => ℕ) d₁ (project n v) r x =
      project n (@Function.update _ (fun _ => ℕ) d₂ v r.val x) := by
  funext t
  by_cases h : t = r
  · subst t
    rw [Function.update_self, project, Function.update_self]
  · rw [Function.update_of_ne h, project, project, Function.update_of_ne (mt Fin.ext h)]

theorem step (i : Instr ℕ P) (h : high i < n) :
    (trim i h).step O (project n v) = Sum.map id (restrict n) (i.step O v) := by
  cases i <;> try rfl
  all_goals
    simp only [trim, Instr.step, Sum.map_inr, restrict]
    exact congrArg (fun f => Sum.inr (_, f)) (update_project ..)

theorem fit (h : Fits v w) : bitSpace (project n v) ≤ w := by
  simpa only [Finset.sum_map] using! h (Finset.univ.map (⟨Fin.val, Fin.val_injective⟩ :
    Fin n ↪ ℕ))

variable [Fintype P] (m : P → Instr ℕ P) (start : P)
variable (h₃ : 3 ≤ n) (h : ∀ p, high (m p) < n)

def build (h₃ : 3 ≤ n) (h : ∀ p, high (m p) < n) : Machine where
  Reg := Fin n
  PC := P
  start := start
  input := ⟨fun i => ⟨i, lt_of_lt_of_le i.isLt h₃⟩, fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)⟩
  instr p := trim (m p) (h p)

theorem back {x y} (hst : Move m O s w x y) {b}
    (hy : (build m start h₃ h).Halts O w s (restrict n y) b) :
    (build m start h₃ h).Halts O w s (restrict n x) b := by
  refine .next ⟨fit hst.1, ?_⟩ ?_ hy
  · exact (reads (m x.1) (h _)).symm.mp hst.2.1
  · exact (step (m x.1) (h _)).trans (by rw [hst.2.2]; rfl)

theorem backPath {x y} (hp : Path m O s w x y) {b}
    (hy : (build m start h₃ h).Halts O w s (restrict n y) b) :
    (build m start h₃ h).Halts O w s (restrict n x) b := by
  induction hp with
  | refl => exact hy
  | tail _ hst ih => exact ih (back _ _ _ _ hst hy)

theorem done {p : P} {b : Bool} (hb : m p = .halt b) (hv : Fits v w) :
    (build m start h₃ h).Halts O w s (restrict n (p, v)) b := by
  refine .done ⟨fit hv, (reads (m p) (h _)).symm.mp ?_⟩ ((step (m p) (h _)).trans ?_) <;>
    rw [hb]
  · trivial
  · rfl

end Finite

def initial (x y z : ℕ) : Mem :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then z else 0

theorem initial_fits (x y z : ℕ) :
    Fits (initial x y z) (z.size + y.size + x.size) := by
  have : initial x y z = put (put (put (fun _ => 0) 2 z) 1 y) 0 x := by
    funext i
    simp only [initial, put, Function.update_apply]
  rw [this, ← zero_add z.size]
  exact ((Fits.zero.put _ _).put _ _).put _ _

theorem Finite.init {P : Type} [Fintype P] {n : ℕ} (m : P → Instr ℕ P) (start : P)
    (h₃ : 3 ≤ n) (h : ∀ p, high (m p) < n) (x y z : ℕ) :
    (build m start h₃ h).init x y z = restrict n (start, initial x y z) := by
  refine Prod.ext rfl ?_
  funext i
  simp only [Machine.init, build, restrict, project, initial, Fin.ext_iff]
  rfl

/-- Plug in halt continuations and close to a finite machine. -/
theorem Cmd.compile (c : Cmd Bool) :
    ∃ M : Machine, ∀ {x y z O s w v b}, c.Exec O s w (initial x y z) v b →
      Fits v w → M.Halts O w s (M.init x y z) b := by
  let m : c.L ⊕ Bool → Instr ℕ (c.L ⊕ Bool) :=
    Sum.elim (c.code .inl .inr) Instr.halt
  let n := (∑ p, Finite.high (m p)) + 3
  have h : ∀ p, Finite.high (m p) < n := fun p =>
    lt_of_le_of_lt (Finset.single_le_sum (f := fun p => Finite.high (m p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)) (Nat.lt_add_of_pos_right (by decide))
  refine ⟨Finite.build m (.inl c.start) (Nat.le_add_left ..) h,
    fun he hv => ?_⟩
  rw [Finite.init]
  exact Finite.backPath _ _ _ _ (he m .inl .inr (fun _ => rfl))
    (Finite.done _ _ _ _ rfl hv)

end OAI.MathematicalPhysics.NewtonianGravity.NC.RAM

/-!
# Programming with space budgets

Introduce a calculus for computing register values in bounded space. The
budget tracks transient space **beyond** the read-only arguments, uniformly
up to a constant times a "scale". Either the scale is polylogarithmic, so
doesn't matter for rates, or we use the calculus just to prove linear space
bounds with unspecified constant.

* `Proc`, `Valid`: register expressions, correctness with cleanup and
  additive space accounting.
* `Can`, `Light`: the resulting computability predicates.
* Basic combinators: let, branch, bit operations, input read.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.NC.RAM

open Filter

variable {R : Type}

/-- Extend a tuple of numbers (values or register addresses). -/
def addReg (f : R → ℕ) (x : ℕ) : Option R → ℕ
  | none => x
  | some r => f r

/-- Code parameterized by scratch base, register locations, and destination.
Returns with the value in the destination, and cleans up. -/
abbrev Proc (R : Type) := ℕ → (R → ℕ) → ℕ → Cmd Unit

structure Loaded (n : ℕ) (l vars : R → ℕ) (v : Mem) : Prop where
  low : ∀ r, l r < n
  val : ∀ r, v (l r) = vars r
  clean : ∀ i, n ≤ i → v i = 0

/-- An unused register below scratch. -/
structure Free (n : ℕ) (l : R → ℕ) (v : Mem) (d : ℕ) : Prop where
  low : d < n
  disj : ∀ r, l r ≠ d
  zero : v d = 0

/-- Correctness at budget `b`: in an arbitrary caller frame, the code writes
the destination and cleans up after itself, with peak space ≤ area of the
frame + `b`. -/
structure Valid (p : Proc R) (O : Bits) (s : Set ℕ) (vars : R → ℕ)
    (b x : ℕ) : Prop where
  size : x.size ≤ b
  run : ∀ {n l d v w}, Loaded n l vars v → Free n l v d → Fits v w →
    (p n l d).Exec O s (w+b) v (put v d x) ()

section Memory
variable {n m : ℕ} {l vars : R → ℕ} {v : Mem} {d t x : ℕ}

theorem Loaded.mono (h : Loaded n l vars v) (hm : n ≤ m) : Loaded m l vars v :=
  ⟨fun _ => lt_of_lt_of_le (h.low _) hm, h.val, fun _ hi => h.clean _ (hm.trans hi)⟩

theorem Free.mono (h : Free n l v d) (hm : n ≤ m) : Free m l v d :=
  ⟨lt_of_lt_of_le h.low hm, h.disj, h.zero⟩

theorem Loaded.fresh (h : Loaded n l vars v) (hd : n ≤ d) (hm : d < m) : Free m l v d :=
  ⟨hm, fun _ => ne_of_lt (lt_of_lt_of_le (h.low _) hd), h.clean _ hd⟩

theorem Loaded.write (h : Loaded n l vars v) (hd : Free n l v d) :
    Loaded n l vars (put v d x) :=
  ⟨h.low, fun _ => (put_other (hd.disj _)).trans (h.val _),
    fun _ hi => (put_other (ne_of_gt (lt_of_lt_of_le hd.low hi))).trans (h.clean _ hi)⟩

theorem Free.write (h : Free n l v d) (ht : d ≠ t) : Free n l (put v t x) d :=
  ⟨h.low, h.disj, (put_other ht).trans h.zero⟩

theorem Loaded.addReg (h : Loaded n l vars v) (hd : d < n) (hx : v d = x) :
    Loaded n (RAM.addReg l d) (RAM.addReg vars x) v := by
  refine ⟨?_, ?_, h.clean⟩
  · rintro (_|_); exact hd; exact h.low _
  · rintro (_|_); exact hx; exact h.val _

theorem Free.addReg (h : Free n l v d) (ht : t ≠ d) : Free n (RAM.addReg l t) v d := by
  refine ⟨h.low, ?_, h.zero⟩
  rintro (_|_); exact ht; exact h.disj _

end Memory

section
variable {O : Bits} {s : Set ℕ} {vars : R → ℕ} {b c x : ℕ}

theorem Valid.mono {p : Proc R} (h : Valid p O s vars b x) (hc : b ≤ c) :
    Valid p O s vars c x :=
  ⟨h.size.trans hc, fun hl hd hv => (h.run hl hd hv).mono (Nat.add_le_add_left hc _)⟩

def bind (p : Proc R) (q : Proc (Option R)) : Proc R :=
  fun n l d => (p (n+1) l n).seq
    ((q (n+1) (addReg l n) d).seq (Cmd.clear n))

theorem Valid.bind {p : Proc R} {q : Proc (Option R)} {y k : ℕ}
    (hp : Valid p O s vars b x) (hq : Valid q O s (addReg vars x) c y)
    (hb : b ≤ k) (hc : x.size + c ≤ k) :
    Valid (RAM.bind p q) O s vars k y := by
  have hy := hq.size
  refine ⟨by omega, ?_⟩
  intro n l d v w hl hd hv
  have hf := hl.fresh le_rfl (Nat.lt_succ_self _)
  have hl' := hl.mono (Nat.le_succ n)
  have hd' := hd.mono (Nat.le_succ n)
  have h₁ := hp.run hl' hf hv
  have h₂ := hq.run ((hl'.write hf).addReg hf.low (put_self ..))
    ((hd'.write hd.low.ne).addReg hd.low.ne') (hv.put _ _)
  apply Cmd.Exec.seq (h₁.mono (by omega))
  apply Cmd.Exec.seq (h₂.mono (by omega))
  rw [put_comm hd.low.ne']
  exact Cmd.clear_put (((hv.put d y).put n x).mono (by omega)) (hf.write hd.low.ne').zero

end

/-! ### Computation environments -/

structure Env (α : Type*) where
  l : Filter α
  z : α → ℕ
  pos : ∀ a, 0 < z a
  o : α → Bits
  reads : α → Set ℕ
  Reg : Type
  vals : α → Reg → ℕ

variable {α β γ : Type*}

def Can (E : Env α) (b x : α → ℕ) : Prop :=
  ∃ (p : Proc E.Reg) (k : ℕ),
    ∀ᶠ a in E.l, Valid p (E.o a) (E.reads a) (E.vals a) (b a + k*E.z a) (x a)

/-- Linear in the scale. -/
abbrev Light (E : Env α) := Can E (fun _ => 0)

/-- Size comparison allowing an additive multiple of the scale. -/
def Le (E : Env α) (f g : α → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ a in E.l, f a ≤ g a + k*E.z a

abbrev Thin (E : Env α) (f : α → ℕ) := Le E f (fun _ => 0)

abbrev Small (E : Env α) (x : α → ℕ) := Thin E (fun a => (x a).size)

def Resident (E : Env α) (x : α → ℕ) := ∃ r : E.Reg, ∀ a, E.vals a r = x a

structure Extends (E : Env α) (F : Env β) (p : β → α) : Prop where
  tendsto : Tendsto p F.l E.l
  z : ∀ a, E.z (p a) = F.z a
  o : ∀ a, E.o (p a) = F.o a
  reads : ∀ a, E.reads (p a) = F.reads a
  reg : ∃ f : E.Reg → F.Reg, ∀ a r, E.vals (p a) r = F.vals a (f r)

variable {E : Env α} {F : Env β} {p : β → α}

theorem Extends.refl (E : Env α) : Extends E E id :=
  ⟨tendsto_id, fun _ => rfl, fun _ => rfl, fun _ => rfl, id, fun _ _ => rfl⟩

theorem Extends.trans (e : Extends E F p) {G : Env γ} {q} (e' : Extends F G q) :
    Extends E G (fun a => p (q a)) := by
  obtain ⟨f, hf⟩ := e.reg
  obtain ⟨g, hg⟩ := e'.reg
  exact ⟨e.tendsto.comp e'.tendsto, fun _ => (e.z _).trans (e'.z _),
    fun _ => (e.o _).trans (e'.o _), fun _ => (e.reads _).trans (e'.reads _),
    g ∘ f, fun _ _ => (hf _ _).trans (hg _ _)⟩

def Env.on (E : Env α) (s : Set α) := { E with l := E.l ⊓ principal s }

theorem Extends.on (E : Env α) (s) : Extends E (E.on s) id :=
  ⟨tendsto_id.mono_left inf_le_left, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    id, fun _ _ => rfl⟩

theorem Env.eventually_on (E : Env α) {s} {f : α → Prop} :
    (∀ᶠ a in (E.on s).l, f a) ↔ ∀ᶠ a in E.l, a ∈ s → f a :=
  eventually_inf_principal

theorem Env.mem_on (E : Env α) {s} : ∀ᶠ a in (E.on s).l, a ∈ s :=
  E.eventually_on.mpr (Eventually.of_forall fun _ => id)

def Env.fiber (E : Env α) (r : α → β → Prop) : Env (α × β) where
  l := (comap Prod.fst E.l) ⊓ principal {a | r a.1 a.2}
  z a := E.z a.1
  pos _ := E.pos _
  o a := E.o a.1
  reads a := E.reads a.1
  Reg := E.Reg
  vals a := E.vals a.1

theorem Extends.fiber (E : Env α) (r : α → β → Prop) :
    Extends E (E.fiber r) Prod.fst :=
  ⟨tendsto_comap.mono_left inf_le_left, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    id, fun _ _ => rfl⟩

theorem Env.eventually_fiber (E : Env α) {r : α → β → Prop} {f : α × β → Prop} :
    (∀ᶠ a in (E.fiber r).l, f a) ↔ ∀ᶠ x in E.l, ∀ y, r x y → f (x, y) :=
  -- same relation as for NC contexts
  (Ctx.blank (fun _ => 0) E.l).eventually_fiber (r := r) (p := f)

theorem Env.mem_fiber (E : Env α) {r : α → β → Prop} :
    ∀ᶠ a in (E.fiber r).l, r a.1 a.2 :=
  E.eventually_fiber.mpr (Eventually.of_forall fun _ _ => id)

def Env.give (E : Env α) (x : α → ℕ) : Env α :=
  { E with Reg := Option E.Reg, vals := fun a => addReg (E.vals a) (x a) }

theorem Extends.give (E : Env α) (x) : Extends E (E.give x) id :=
  ⟨tendsto_id, fun _ => rfl, fun _ => rfl, fun _ => rfl, some, fun _ _ => rfl⟩

variable {b c f g x y : α → ℕ}

theorem Resident.given (E : Env α) (x) : Resident (E.give x) x :=
  ⟨none, fun _ => rfl⟩

theorem Resident.lift (h : Resident E x) (e : Extends E F p) :
    Resident F (fun a => x (p a)) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨f, hf⟩ := e.reg
  exact ⟨f r, fun _ => (hf _ _).symm.trans (hr _)⟩

namespace Le

theorem of_le (h : ∀ᶠ a in E.l, f a ≤ g a) : Le E f g :=
  ⟨0, h.mono fun _ h => h.trans (Nat.le_add_right ..)⟩

theorem refl : Le E f f := of_le (Eventually.of_forall fun _ => le_rfl)

theorem zero : Le E (fun _ => 0) f := of_le (Eventually.of_forall fun _ => Nat.zero_le _)

theorem trans (h : Le E f g) (k : Le E g b) : Le E f b := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  refine ⟨i+j, (hi.and hj).mono fun _ ⟨e, e'⟩ => ?_⟩
  rw [Nat.add_mul]
  omega

theorem mono (h : Le E f g) (hb : ∀ᶠ a in E.l, b a ≤ f a) : Le E b g :=
  (of_le hb).trans h

theorem lift (h : Le E f g) (e : Extends E F p) :
    Le F (fun a => f (p a)) (fun a => g (p a)) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, (e.tendsto.eventually hi).mono fun _ h => by rw [← e.z]; exact h⟩

theorem add (h : Le E f b) (k : Le E g c) :
    Le E (fun a => f a + g a) (fun a => b a + c a) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := k
  refine ⟨i+j, (hi.and hj).mono fun _ ⟨e, e'⟩ => ?_⟩
  rw [Nat.add_mul]
  dsimp only
  omega

theorem add_zero (h : Le E f b) (k : Thin E g) : Le E (fun a => f a + g a) b :=
  h.add k

theorem zero_add (h : Thin E f) (k : Le E g b) : Le E (fun a => f a + g a) b := by
  simpa only [Nat.zero_add] using h.add k

end Le

theorem Thin.const (k : ℕ) : Thin E (fun _ => k) := by
  refine ⟨k, Eventually.of_forall fun a => ?_⟩
  rw [zero_add]
  exact Nat.le_mul_of_pos_right k (E.pos a)

theorem Thin.scale : Thin E E.z :=
  ⟨1, Eventually.of_forall fun _ => by rw [zero_add, one_mul]⟩

theorem Le.plus (h : Thin E f) (k : Thin E g) : Thin E (fun a => f a + g a) :=
  h.add_zero k

namespace Can

theorem size (h : Can E b x) : Le E (fun a => (x a).size) b := by
  obtain ⟨_, k, hk⟩ := h
  exact ⟨k, hk.mono fun _ h => h.size⟩

theorem congr (h : Can E b x) (he : x =ᶠ[E.l] y) : Can E b y := by
  obtain ⟨pr, k, hk⟩ := h
  exact ⟨pr, k, (hk.and he).mono fun _ h => by rw [← h.2]; exact h.1⟩

theorem of_le (h : Can E b x) (hle : Le E b c) : Can E c x := by
  obtain ⟨pr, i, hi⟩ := h
  obtain ⟨j, hj⟩ := hle
  exact ⟨pr, i+j, (hi.and hj).mono fun _ ⟨h, e⟩ => h.mono (by rw [Nat.add_mul]; omega)⟩

theorem lift (h : Can E b x) (e : Extends E F p) :
    Can F (fun a => b (p a)) (fun a => x (p a)) := by
  obtain ⟨f, hf⟩ := e.reg
  obtain ⟨pr, k, hk⟩ := h
  refine ⟨fun n l => pr n (l ∘ f), k, (e.tendsto.eventually hk).mono fun a ha => ?_⟩
  rw [← e.z, ← e.o, ← e.reads]
  refine ⟨ha.size, ?_⟩
  intro n l d v w hl hd hv
  exact ha.run (l := l ∘ f)
    ⟨fun _ => hl.low _, fun _ => (hl.val _).trans (hf a _).symm, hl.clean⟩
    ⟨hd.low, fun _ => hd.disj _, hd.zero⟩ hv

theorem on (h : Can E b x) (s) : Can (E.on s) b x := h.lift (.on _ _)

theorem bind (h : Can E b x) (k : Can (E.give x) c y)
    (hb : Le E b f) (hc : Le E (fun a => (x a).size + c a) f) : Can E f y := by
  obtain ⟨pr, i, hi⟩ := h.of_le hb
  obtain ⟨q, j, hj⟩ := k
  obtain ⟨k, hk⟩ := hc
  change ∀ᶠ a in E.l, Valid q (E.o a) (E.reads a) (addReg (E.vals a) (x a))
    (c a + j * E.z a) (y a) at hj
  refine ⟨RAM.bind pr q, i+j+k, ?_⟩
  filter_upwards [hi, hj, hk] with a h k e
  rw [Nat.add_mul, Nat.add_mul]
  exact h.bind k (by omega) (by omega)

theorem bindSmall (h : Can E b x) (sx : Small E x) (k : Can (E.give x) b y) :
    Can E b y :=
  h.bind k Le.refl (sx.zero_add Le.refl)

/-- Copy a resident. -/
theorem resident (hx : Resident E x) (sx : Le E (fun a => (x a).size) b) :
    Can E b x := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨i, hi⟩ := sx
  refine ⟨fun _ l d => Cmd.copy d (l r), i, hi.mono fun a ha => ⟨ha, ?_⟩⟩
  intro _ _ _ _ _ hl _ hv
  rw [← hr, ← hl.val r]
  exact Cmd.copy_exec (hv.mono (Nat.le_add_right ..))

theorem branch (h : Can E b x)
    (ht : Can (E.on {a | x a = 0}) b y)
    (hf : Can (E.on {a | x a ≠ 0}) b y) : Can E b y := by
  obtain ⟨p, i, hi⟩ := h
  obtain ⟨t, j, hj⟩ := ht
  obtain ⟨f, k, hk⟩ := hf
  let q (c : Bool) : Proc E.Reg := if c then t else f
  refine ⟨fun n l d => (p n l d).seq ((Cmd.take d).bind (fun c => q c n l d)), i+j+k, ?_⟩
  filter_upwards [hi, E.eventually_on.mp hj, E.eventually_on.mp hk] with a hp ht' hf'
  let cost := b a + (i+j+k)*E.z a
  have hq : Valid (q (decide (x a = 0))) (E.o a) (E.reads a) (E.vals a) cost (y a) := by
    simp only [q, decide_eq_true_eq]
    dsimp only [Env.on] at ht' hf'
    split
    · exact (ht' ‹_›).mono (by unfold cost; rw [Nat.add_mul, Nat.add_mul]; omega)
    · exact (hf' ‹_›).mono (by unfold cost; rw [Nat.add_mul, Nat.add_mul]; omega)
  have hp' := hp.mono (show _ ≤ cost by unfold cost; rw [Nat.add_mul, Nat.add_mul]; omega)
  refine ⟨hq.size, ?_⟩
  intro n l d v w hl hd hv
  exact (hp'.run hl hd hv).seq
    ((Cmd.take_put ((hv.put _ _).mono (Nat.add_le_add_left hp'.size _)) hd.zero).bind
      (hq.run hl hd hv))

theorem zero : Can E b (fun _ => 0) := by
  refine ⟨fun _ _ d => Cmd.clear d, 0, Eventually.of_forall fun _ => ⟨?_, ?_⟩⟩
  · rw [Nat.size_zero]; exact Nat.zero_le _
  · exact fun _ _ hv => Cmd.clear_exec (hv.mono (Nat.le_add_right ..))

theorem unary (h : Can E b x) (U : ℕ → Cmd Unit)
    (hy : ∀ᶠ a in E.l, (y a).size ≤ (x a).size+1 ∧
      ∀ d v w, Fits v w → (U d).Exec (E.o a) (E.reads a)
        (w + (x a).size) (put v d (x a)) (put v d (y a)) ()) :
    Can E b y := by
  obtain ⟨p, i, hi⟩ := h
  refine ⟨fun n l d => (p n l d).seq (U d), i+1, ?_⟩
  filter_upwards [hi, hy] with a hp hy
  have sx := hp.size
  have sy := hy.1
  have hz := E.pos a
  rw [Nat.succ_mul]
  refine ⟨by omega, fun hl hd hv => ?_⟩
  exact ((hp.run hl hd hv).mono (by omega)).seq ((hy.2 _ _ _ hv).mono (by omega))

end Can

theorem size_half (x : ℕ) : (x/2).size ≤ x.size :=
  Nat.size_le_size (Nat.div_le_self ..)

theorem size_push (x : ℕ) (z : Bool) : (2*x + z.toNat).size ≤ x.size+1 := by
  rw [Nat.size_le, pow_succ']
  have := Nat.lt_size_self x
  cases z <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem size_bit (z : Bool) : z.toNat.size ≤ 1 := by cases z <;> decide

namespace Cmd

variable {O : Bits} {s : Set ℕ} {d w x : ℕ} {z : Bool} {v : Mem}

theorem push_put (h : Fits (put v d x) w) :
    (push d z).Exec O s w (put v d x) (put v d (2*x + z.toNat)) () := by
  simpa only [put_put, put_self] using push_exec (O := O) (s := s) (r := d) (b := z) h

theorem pop_put (h : Fits (put v d x) w) :
    (pop d).Exec O s w (put v d x) (put v d (x/2)) (x.testBit 0) := by
  simpa only [put_put, put_self] using pop_exec (O := O) (s := s) (r := d) h

def writeBit (d : ℕ) (z : Bool) := (clear d).seq (push d z)

theorem writeBit_put (hv : Fits v w) (h : Fits (put v d x) w) :
    (writeBit d z).Exec O s w (put v d x) (put v d z.toNat) () := by
  have hc := clear_exec (O := O) (s := s) (r := d) h
  rw [put_put] at hc
  have hf := hv.put d 0
  rw [Nat.size_zero, add_zero] at hf
  apply hc.seq
  simpa only [mul_zero, zero_add] using push_put (O := O) (s := s) (z := z) hf

end Cmd

namespace Can

theorem push (h : Can E b x) (z : Bool) : Can E b (fun a => 2*x a + z.toNat) :=
  h.unary (fun d => Cmd.push d z) (Eventually.of_forall fun _ =>
    ⟨size_push .., fun _ _ _ hv => Cmd.push_put (hv.put _ _)⟩)

theorem half (h : Can E b x) : Can E b (fun a => x a / 2) :=
  h.unary (fun d => (Cmd.pop d).map (fun _ => ())) (Eventually.of_forall fun _ =>
    ⟨(size_half _).trans (Nat.le_succ _), fun _ _ _ hv =>
      (Cmd.pop_put (hv.put _ _)).map (f := fun _ => ())⟩)

theorem low (h : Can E b x) : Can E b (fun a => ((x a).testBit 0).toNat) :=
  h.unary (fun d => (Cmd.pop d).bind (Cmd.writeBit d)) (Eventually.of_forall fun _ =>
    ⟨(size_bit _).trans (Nat.succ_pos _), fun _ _ _ hv =>
      (Cmd.pop_put (hv.put _ _)).bind
        (Cmd.writeBit_put (hv.mono (Nat.le_add_right ..))
          ((hv.put _ _).mono (Nat.add_le_add_left (size_half _) _)))⟩)

theorem ask (h : Can E b x) (hs : ∀ᶠ a in E.l, x a ∈ E.reads a) :
    Can E b (fun a => (E.o a (x a)).toNat) := by
  apply h.unary (fun d => (Cmd.ask d).bind (Cmd.writeBit d))
  refine hs.mono fun a ha => ⟨(size_bit _).trans (Nat.succ_pos _), fun d v w hv => ?_⟩
  have hm := Cmd.ask_exec (O := E.o a) (s := E.reads a) (r := d)
    (hv.put d (x a)) (by rw [put_self]; exact ha)
  rw [put_self] at hm
  exact hm.bind (Cmd.writeBit_put (hv.mono (Nat.le_add_right ..)) (hv.put _ _))

theorem const (k : ℕ) : Can E b (fun _ => k) := by
  induction k using Nat.binaryRec with
  | zero => exact zero
  | bit z k ih =>
    cases z
    · exact ih.push false
    · exact ih.push true

end Can

open Classical in
def flag (p : Prop) : ℕ := if p then 1 else 0

theorem flag_true {p : Prop} (h : p) : flag p = 1 := ite_eq_left h
theorem flag_false {p : Prop} (h : ¬ p) : flag p = 0 := ite_eq_right h

theorem flag_zero {p : Prop} : flag p = 0 ↔ ¬ p :=
  ⟨fun h hp => Nat.succ_ne_zero _ ((flag_true hp).symm.trans h), flag_false⟩

theorem flag_bool (b : Bool) : flag (b = true) = b.toNat := by
  cases b
  · exact flag_false (by decide)
  · exact flag_true rfl

namespace Can

variable {q r : α → Prop}

theorem flag_congr (h : Can E b (fun a => flag (q a))) (he : ∀ᶠ a in E.l, q a ↔ r a) :
    Can E b (fun a => flag (r a)) :=
  h.congr (he.mono fun _ e => congrArg flag (propext e))

theorem cases (h : Can E b (fun a => flag (q a)))
    (ht : Can (E.on {a | q a}) b x) (hf : Can (E.on {a | ¬ q a}) b x) :
    Can E b x := by
  apply h.branch
  · simp only [flag_zero]
    exact hf
  · simp only [ne_eq, flag_zero, not_not]
    exact ht

theorem ite [DecidablePred q] (h : Can E b (fun a => flag (q a)))
    (ht : Can E b x) (hf : Can E b y) :
    Can E b (fun a => if q a then x a else y a) :=
  h.cases ((ht.on _).congr (E.mem_on.mono fun _ ha => (ite_eq_left ha).symm))
    ((hf.on _).congr (E.mem_on.mono fun _ ha => (ite_eq_right ha).symm))

theorem isZero (h : Can E b x) : Can E b (fun a => flag (x a = 0)) :=
  h.branch ((const 1).congr (E.mem_on.mono fun _ ha => (flag_true ha).symm))
    ((const 0).congr (E.mem_on.mono fun _ ha => (flag_false ha).symm))

theorem not (h : Can E b (fun a => flag (q a))) :
    Can E b (fun a => flag (¬ q a)) :=
  h.isZero.flag_congr (Eventually.of_forall fun _ => flag_zero)

theorem isTrue {z : α → Bool} (h : Can E b (fun a => (z a).toNat)) :
    Can E b (fun a => flag (z a = true)) :=
  h.congr (Eventually.of_forall fun _ => (flag_bool _).symm)

theorem pushBit {z : α → Bool} (h : Can E b x) (hz : Can E b (fun a => (z a).toNat)) :
    Can E b (fun a => 2*x a + (z a).toNat) :=
  (hz.isTrue.ite (h.push true) (h.push false)).congr
    (Eventually.of_forall fun a => by dsimp only; cases z a <;> rfl)

theorem small (h : Light E x) : Small E x := h.size

theorem up (h : Light E x) : Can E b x := h.of_le Le.zero

end Can

/-! ### Installing the three inputs -/

def start (l : Filter α) (z : α → ℕ) (pos : ∀ a, 0 < z a) (o : α → Bits)
    (reads : α → Set ℕ) (x y t : α → ℕ) : Env α where
  l := l
  z := z
  pos := pos
  o := o
  reads := reads
  Reg := Fin 3
  vals a i := initial (x a) (y a) (t a) i

variable {l : Filter α} {z : α → ℕ} {pos : ∀ a, 0 < z a}
  {o : α → Bits} {reads : α → Set ℕ} {t : α → ℕ}

theorem Resident.in0 : Resident (start l z pos o reads x y t) x :=
  ⟨(0 : Fin 3), fun _ => rfl⟩

theorem Resident.in1 : Resident (start l z pos o reads x y t) y :=
  ⟨(1 : Fin 3), fun _ => rfl⟩

theorem Resident.in2 : Resident (start l z pos o reads x y t) t :=
  ⟨(2 : Fin 3), fun _ => rfl⟩

theorem Can.compile {out : α → Bool}
    (h : Can (start l z pos o reads x y t) b (fun a => (out a).toNat)) :
    ∃ (M : Machine) (k : ℕ), ∀ᶠ a in l,
      M.Halts (o a) ((t a).size + (y a).size + (x a).size + (b a + k*z a))
        (reads a) (M.init (x a) (y a) (t a)) (out a) := by
  obtain ⟨p, k, hk⟩ := h
  obtain ⟨M, hM⟩ := Cmd.compile
    ((p 4 Fin.val 3).seq ((Cmd.test 3).map Bool.not))
  refine ⟨M, k, hk.mono fun a ha => ?_⟩
  let v := initial (x a) (y a) (t a)
  have hl : Loaded 4 (fun i : Fin 3 => i.val) (fun i => v i) v := by
    refine ⟨fun i => Nat.lt_succ_of_lt i.isLt, fun _ => rfl, fun i hi => ?_⟩
    unfold v initial
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hd : Free 4 (fun i : Fin 3 => i.val) v 3 :=
    ⟨by decide, fun i => i.isLt.ne, rfl⟩
  have hv := initial_fits (x a) (y a) (t a)
  have hf := (hv.put 3 _).mono (Nat.add_le_add_left ha.size _)
  refine hM ((ha.run hl hd hv).seq ?_) hf
  have hm := (Cmd.test_exec (O := o a) (s := reads a) (r := 3) hf).map (f := Bool.not)
  have e (z : Bool) : (!(decide (z.toNat = 0))) = z := by cases z <;> rfl
  rw [put_self, e] at hm
  exact hm

theorem Can.compileSmall {out : α → Bool}
    (h : Can (start l z pos o reads x y t) b (fun a => (out a).toNat))
    (hx : Small (start l z pos o reads x y t) x)
    (hy : Small (start l z pos o reads x y t) y)
    (ht : Small (start l z pos o reads x y t) t) :
    ∃ (M : Machine) (k : ℕ), ∀ᶠ a in l,
      M.Halts (o a) (b a + k*z a) (reads a) (M.init (x a) (y a) (t a)) (out a) := by
  obtain ⟨M, i, hM⟩ := h.compile
  obtain ⟨j, hj⟩ := (ht.plus hy).plus hx
  refine ⟨M, i+j, (hM.and hj).mono fun _ ⟨hm, e⟩ => hm.mono ?_ (fun _ => id)⟩
  dsimp only [start] at e
  rw [Nat.add_mul]
  omega

end OAI.MathematicalPhysics.NewtonianGravity.NC.RAM

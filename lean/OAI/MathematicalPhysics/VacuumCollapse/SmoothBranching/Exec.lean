module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Tactic.DeriveCountable

/-!
# Tiny programs (Vh, Vs)

We single out a convenient subclass of the space-time bounded algorithms
of Vh/Vs: fixed programs operating on words of a given width. They have a
loop which runs exactly once per word. This module defines

* `Tiny`: closure rules for functions, with word width `w` varying, on
  fixed-size tuples;
* `Program`: countable expression syntax for writing `Tiny` functions.
  Input variables are de Bruijn indexed.

Downstream it suffices to implement the few `Tiny` closure rules on the
cellular automaton. There is no dependence on models of computability
outside what is explicitly implemented like this.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Exec

set_option autoImplicit false

@[expose] public section

noncomputable section

abbrev Word (w : ℕ) := Fin (2 ^ w)
abbrev Tuple (w n : ℕ) := Fin n → Word w
abbrev Fn (n m : ℕ) := ∀ w, Tuple w n → Tuple w m

inductive Tiny : {n m : ℕ} → Fn n m → Prop where
  | zero : Tiny (n := 0) (m := 1) (fun _ _ _ => 0)
  | succ : Tiny (n := 1) (m := 1) (fun _ x _ => x 0 + 1)
  | mux : Tiny (n := 4) (m := 1) (fun _ x _ => if x 0 < x 1 then x 2 else x 3)
  | reindex {n m} (r : Fin m → Fin n) : Tiny (fun _ x => x ∘ r)
  | cons {n m} {f : Fn n 1} {g : Fn n m} (hf : Tiny f) (hg : Tiny g) :
      Tiny (m := m+1) (fun w x => Fin.cons (f w x 0) (g w x))
  | comp {n m k} {f : Fn n m} {g : Fn m k} (hg : Tiny g) (hf : Tiny f) :
      Tiny (fun w x => g w (f w x))
  | iter {n} {f : Fn n n} (hf : Tiny f) :
      Tiny (fun w => (f w)^[2^w])

set_option genSizeOf false in
/-- Scalar expressions, with indexed inputs. `scan p q` starts an
accumulator at `p`, traverses the words in order, and uses `q` to
update the accumulator (slot 0 = current iteration number,
slot 1 = current accumulator, slots above = other inputs). -/
inductive Program where
  | var (i : ℕ)
  | zero
  | succ (p : Program)
  | mux (p q t e : Program)
  | drop (n : ℕ) (p : Program)
  | scan (p q : Program)
  deriving Countable

/-- Prepend to an input stream. -/
def push {α : Type} (x : α) (f : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => f i

/-- A finite recurrence. -/
def walk {α : Type} (x : α) (f : ℕ → α → α) : ℕ → α :=
  Nat.rec x f

def Program.eval {w : ℕ} : Program → (ℕ → Word w) → Word w
  | .var i, x => x i
  | .zero, _ => 0
  | .succ p, x => p.eval x + 1
  | .mux p q t e, x => if p.eval x < q.eval x then t.eval x else e.eval x
  | .drop n p, x => p.eval (fun i => x (n+i))
  | .scan p q, x =>
      walk (p.eval x) (fun i a => q.eval (push (Fin.ofNat _ i) (push a x))) (2^w)

namespace Program

/-- Wrapper using natural numbers throughout. Inputs are read modulo
`2^w`; outputs always belong to the word range. -/
def run (p : Program) (w : ℕ) (x : ℕ → ℕ) : ℕ :=
  (eval (w := w) p (fun i => Fin.ofNat _ (x i))).val

theorem bound (p : Program) (w : ℕ) (x : ℕ → ℕ) : p.run w x < 2^w :=
  (eval (w := w) p _).isLt

variable (p q t e : Program) (w : ℕ) (x : ℕ → ℕ)

theorem run_var (i : ℕ) : (var i).run w x = x i % 2^w := by
  rw [run, eval]
  rfl

theorem run_zero : zero.run w x = 0 := by
  rw [run, eval, Fin.val_zero]

private theorem val_next {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1).val = (i.val + 1) % n :=
  Nat.add_mod_mod ..

theorem run_succ : p.succ.run w x = (p.run w x + 1) % 2^w := by
  rw [run, eval, val_next]
  rfl

theorem run_mux : (mux p q t e).run w x =
    if p.run w x < q.run w x then t.run w x else e.run w x := by
  rw [run, eval, apply_ite Fin.val]
  rfl

theorem run_drop (n : ℕ) : (drop n p).run w x = p.run w (fun i => x (n+i)) := by
  rw [run, eval]
  rfl

theorem run_scan : (scan p q).run w x =
    walk (p.run w x) (fun i a => q.run w (push i (push a x))) (2^w) := by
  let X : ℕ → Word w := fun i => Fin.ofNat _ (x i)
  let F (i : ℕ) (a : Word w) := q.eval (push (Fin.ofNat _ i) (push a X))
  let G (i a : ℕ) := q.run w (push i (push a x))
  have step i a : (F i a).val = G i a.val := by
    unfold F G run
    congr 2
    funext j
    match j with
    | 0 => rfl
    | 1 => exact (Fin.ofNat_val_eq_self _).symm
    | _+2 => rfl
  rw [run, eval]
  suffices ∀ n, (walk (p.eval X) F n).val = walk (p.run w x) G n from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact (step n _).trans (congrArg (G n) ih)

end Program

variable {n m : ℕ}

theorem Tiny.congr {f g : Fn n m} (hf : Tiny f) (h : ∀ w x, f w x = g w x) :
    Tiny g :=
  (funext fun w => funext (h w) : f = g) ▸ hf

theorem Tiny.id : Tiny (n := n) (fun _ x => x) :=
  reindex fun i => i

theorem Tiny.nil : Tiny (n := n) (fun _ _ => Fin.elim0) :=
  (reindex Fin.elim0).congr fun _ _ => funext fun i => Fin.elim0 i

/-- `Tiny` for one output. -/
def TinyOne (f : ∀ w, Tuple w n → Word w) : Prop :=
  Tiny (m := 1) (fun w x _ => f w x)

namespace TinyOne

variable {f g h k : ∀ w, Tuple w n → Word w}

theorem comp {g : Fn m n} (hf : TinyOne f) (hg : Tiny g) :
    TinyOne (fun w x => f w (g w x)) :=
  Tiny.comp hf hg

theorem cons {g : Fn n m} (hf : TinyOne f) (hg : Tiny g) :
    Tiny (m := m+1) (fun w x => Fin.cons (f w x) (g w x)) :=
  Tiny.cons hf hg

theorem congr (hf : TinyOne f) (h : ∀ w x, f w x = g w x) : TinyOne g :=
  (funext fun w => funext (h w) : f = g) ▸ hf

theorem proj (i : Fin n) : TinyOne (fun _ x => x i) :=
  Tiny.reindex fun _ => i

theorem zero : TinyOne (n := n) (fun _ _ => 0) :=
  Tiny.zero.comp Tiny.nil

theorem succ (hf : TinyOne f) : TinyOne (fun w x => f w x + 1) :=
  Tiny.succ.comp hf

theorem mux (hf : TinyOne f) (hg : TinyOne g) (hh : TinyOne h) (hk : TinyOne k) :
    TinyOne (fun w x => if f w x < g w x then h w x else k w x) :=
  Tiny.mux.comp (hf.cons (hg.cons (hh.cons (hk.cons Tiny.nil))))

/-- Pack slots 0 and 1 with counter and accumulator. -/
private def pack {w : ℕ} (c a : Word w) (x : Tuple w n) : Tuple w (n+2) :=
  Fin.cons c (Fin.cons a x)

private def vars {w : ℕ} (x : Tuple w (n+2)) : Tuple w n :=
  Fin.tail (Fin.tail x)

private theorem tiny_vars : Tiny (n := n+2) (fun _ => vars) :=
  Tiny.reindex (fun i => i.succ.succ)

private theorem fold_all (hf : TinyOne f)
    {step : ∀ w, Word w → Word w → Tuple w n → Word w}
    (hs : TinyOne (n := n+2)
      (fun w x => step w (x 0) (x (Fin.succ 0)) (vars x))) :
    TinyOne (fun w x => walk (f w x) (fun i a => step w (Fin.ofNat _ i) a x) (2^w)) := by
  let g : Fn (n+2) (n+2) := fun w x =>
    pack (x 0 + 1) (step w (x 0) (x (Fin.succ 0)) (vars x)) (vars x)
  have hg : Tiny g := (proj 0).succ.cons (hs.cons tiny_vars)
  let init : Fn n (n+2) := fun w x => pack 0 (f w x) x
  have hinit : Tiny init := zero.cons (hf.cons Tiny.id)
  apply ((proj (Fin.succ 0)).comp (hg.iter.comp hinit)).congr
  intro w x
  let traj := walk (f w x) (fun i a => step w (Fin.ofNat _ i) a x)
  have update (c a : Word w) : g w (pack c a x) = pack (c+1) (step w c a x) x := by
    simp only [g, pack, vars, Fin.tail_cons, Fin.cons_zero, Fin.cons_succ]
  have inv (i : ℕ) : (g w)^[i] (init w x) = pack (Fin.ofNat _ i) (traj i) x := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have h : Fin.ofNat (2^w) i + 1 = Fin.ofNat _ (i+1) :=
        Fin.ext ((Program.val_next _).trans (Nat.mod_add_mod ..))
      rw [Function.iterate_succ_apply', ih, update, h]
      rfl
  rw [inv]
  simp only [pack, Fin.cons_succ, Fin.cons_zero, traj]

end TinyOne

open TinyOne in
/-- A program on inputs supplied by Tiny functions yields a Tiny function. -/
theorem Program.tiny (p : Program) (f : ∀ w, Tuple w n → ℕ → Word w)
    (hf : ∀ i, TinyOne (fun w x => f w x i)) :
    TinyOne (fun w x => p.eval (f w x)) := by
  induction p generalizing n with
  | var i => simpa only [eval] using hf i
  | zero => simpa only [eval] using TinyOne.zero (n := n)
  | succ _ ih => simpa only [eval] using (ih f hf).succ
  | mux _ _ _ _ h1 h2 h3 h4 =>
    simpa only [eval] using (h1 f hf).mux (h2 f hf) (h3 f hf) (h4 f hf)
  | drop k _ ih =>
    simp only [eval]
    exact ih (fun w x i => f w x (k+i)) (fun i => hf (k+i))
  | scan p q hp hq =>
    simp only [eval]
    refine fold_all (hp f hf)
      (step := fun w c a x => q.eval (push c (push a (f w x)))) ?_
    apply hq
    intro i
    match i with
    | 0 => exact proj _
    | 1 => exact proj _
    | i+2 => exact (hf i).comp tiny_vars

theorem Tiny.of_components {f : Fn n m}
    (hf : ∀ i, TinyOne (fun w x => f w x i)) : Tiny f := by
  induction m with
  | zero => exact Tiny.nil.congr (fun _ _ => funext fun i => Fin.elim0 i)
  | succ m ih =>
    have ht : Tiny (fun w x => Fin.tail (f w x)) := ih fun i => hf i.succ
    exact ((hf 0).cons ht).congr (fun _ _ => Fin.cons_self_tail _)

namespace Program

/-- Numeric literal (reduced modulo the word bound). -/
def lit (n : ℕ) : Program :=
  Nat.rec zero (fun _ => succ) n

theorem run_lit (n w : ℕ) (x : ℕ → ℕ) : (lit n).run w x = n % 2^w := by
  induction n with
  | zero => rw [Nat.zero_mod]; exact run_zero ..
  | succ n ih =>
    change (lit n).succ.run w x = _
    rw [run_succ, ih, Nat.mod_add_mod]

/-- Branch on values in `[0,n)`. -/
def switch (key : Program) (caseOf : ℕ → Program) (n : ℕ) : Program :=
  Nat.rec zero (fun i p => mux key (lit i) p (caseOf i)) n

theorem run_switch (key : Program) (caseOf : ℕ → Program)
    (n w : ℕ) (x : ℕ → ℕ) (hw : n ≤ 2^w) (hx : key.run w x < n) :
    (switch key caseOf n).run w x = (caseOf (key.run w x)).run w x := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hx)
  | succ n ih =>
    change (mux key (lit n) (switch key caseOf n) (caseOf n)).run w x = _
    rw [run_mux, run_lit, Nat.mod_eq_of_lt hw]
    split
    · exact ih (Nat.le_of_lt hw) ‹_›
    · rw [show key.run w x = n by omega]

/-- At a single width, tables on finite tuples can be hard-coded.
Not uniform in width; for use in a coherence test. -/
theorem table (w n : ℕ) (f : Tuple w n → Word w) :
    ∃ p : Program, ∀ x, p.run w x = f (fun i => Fin.ofNat _ (x i)) := by
  induction n with
  | zero =>
    refine ⟨lit (f Fin.elim0), fun x => ?_⟩
    rw [run_lit, Nat.mod_eq_of_lt (f Fin.elim0).isLt]
    exact congrArg (fun z => (f z).val) (funext fun i => Fin.elim0 i)
  | succ n ih =>
    have h (v : ℕ) := ih (fun z => f (Fin.cons (Fin.ofNat _ v) z))
    let p v := (h v).choose
    refine ⟨switch (var 0) (fun v => drop 1 (p v)) (2^w), fun x => ?_⟩
    rw [run_switch _ _ _ _ _ le_rfl ((var 0).bound ..), run_drop, run_var]
    refine ((h _).choose_spec _).trans ?_
    apply congrArg (fun z => (f z).val)
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.cons_zero]
      exact Fin.ofNat_val_eq_self (Fin.ofNat _ (x 0))
    · rw [Fin.cons_succ, Fin.val_succ, Nat.add_comm]

end Program

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Exec

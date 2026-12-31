module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Exec
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma

/-!
# Universal word machine for Tiny

Every Tiny function compiles into a fixed program over a **fixed finite instruction
set**. Execution is by a simple stack machine designed so that each step is a scan
map on tapes (later here). We prove correctness and an exponential clock bound here.

To keep the compilation proof small, we reason with a Hoare-like judgement `Block`
for transformations of the top portion of the stack. We can assume width much
larger than program length, stack reserve etc.

Also here: Finite-state tape scans; machine step is a scan.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA

set_option autoImplicit false
@[expose] public section
noncomputable section

open Exec hiding Program

set_option backward.isDefEq.respectTransparency.types false in
inductive Op
| drop | dup | swap | hide | restore | zero | inc | mux | enter | exit
deriving DecidableEq, Fintype

abbrev Program := List Op

/-- PC, data stack, auxiliary stack and loop stack (return addresses and counters). -/
structure CPU (w : ℕ) where
  pc : ℕ
  a : List (Word w)
  b : List (Word w)
  back : List ℕ
  count : List (Word w)

namespace CPU

variable {w : ℕ}

def start (args : List (Word w)) : CPU w := ⟨0, args, [], [], []⟩

def top {α : Type} [Zero α] (a : List α) : α := a.headD 0

/-- When popping, truncate: the machine doesn't store entries beyond the first w. -/
def pop (w : ℕ) {α : Type} (a : List α) := a.tail.take (w-1)

def exec (s : CPU w) (op : Op) : CPU w :=
  let t := { s with pc := s.pc + 1 }
  let a1 := pop w s.a
  let a2 := pop w a1
  let a3 := pop w a2
  match op with
  | .drop => { t with a := a1 }
  | .dup => { t with a := top s.a :: s.a }
  | .swap => { t with a := top a1 :: top s.a :: a2 }
  | .hide => { t with a := a1, b := top s.a :: s.b }
  | .restore => { t with a := top s.b :: s.a, b := pop w s.b }
  | .zero => { t with a := 0 :: s.a }
  | .inc => { t with a := (top s.a + 1) :: a1 }
  | .mux => { t with a := (if top s.a < top a1 then top a2 else top a3) :: pop w a3 }
  | .enter => { t with back := t.pc :: s.back, count := 0 :: s.count }
  | .exit =>
    let c := top s.count + 1
    if c = 0 then { t with back := pop w s.back, count := pop w s.count }
    else { s with pc := top s.back, count := c :: pop w s.count }

/-- Execute k instructions. -/
inductive Run (p : Program) : ℕ → CPU w → CPU w → Prop
| nil (s) : Run p 0 s s
| snoc {s t k op} (h : Run p k s t) (fetch : p[t.pc]? = some op) :
    Run p (k+1) s (t.exec op)

end CPU

end
end

noncomputable section
namespace CPU
open Exec hiding Program
variable {w : ℕ}

theorem Run.then {p : Program} {s t u : CPU w} {k l}
    (h : Run p k s t) (h' : Run p l t u) : Run p (k+l) s u := by
  induction h' with
  | nil => exact h
  | snoc _ fetch ih => exact (ih h).snoc fetch

def At (p : Program) (pc : ℕ) (q : Program) : Prop :=
  ∀ i (hi : i < q.length), p[pc+i]? = some q[i]

lemma At.split {p q r : Program} {pc} (h : At p pc (q ++ r)) :
    At p pc q ∧ At p (pc + q.length) r := by
  constructor
  · intro i hi
    rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]
  · intro i hi
    rw [Nat.add_assoc, h _ (by rw [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    congr 2
    omega

lemma At.fetch {p pc op} (h : At p pc [op]) : p[pc]? = some op := h 0 (by simp)

def Fast (time : ℕ → ℕ) := ∃ c : ℕ, ∀ w, 1 ≤ w → time w ≤ (2^w)^c

lemma Fast.one : Fast (fun _ => 1) := ⟨0, fun _ _ => le_rfl⟩

lemma Fast.add {f g} (hf : Fast f) (hg : Fast g) : Fast (fun w => f w + g w) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨max a b + 1, fun w hw => ?_⟩
  have h : 2 ≤ 2^w := Nat.pow_le_pow_right (by decide : 2 > 0) hw
  rw [Nat.pow_succ]
  refine le_trans ?_ (Nat.mul_le_mul_left _ h)
  rw [Nat.mul_two]
  exact Nat.add_le_add
    ((ha w hw).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..)))
    ((hb w hw).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..)))

lemma Fast.repeat {f} (hf : Fast f) : Fast (fun w => f w * 2^w) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a+1, fun w hw => Nat.mul_le_mul_right _ (ha w hw)⟩

variable {Γ : ℕ → Type}
abbrev Val (Γ : ℕ → Type) := ∀ w, Γ w → Word w
def put (x : Γ w) (a : List (Word w)) : List (Val Γ) → List (Word w)
| [] => a
| v :: vs => v w x :: put x a vs

/-- A program replacing one stack prefix by another, with fixed reserve. -/
def Block (vs us : List (Val Γ)) : Prop :=
  ∃ (q : Program) (r : ℕ) (time : ℕ → ℕ), Fast time ∧
    ∀ w (x : Γ w) (a b : List (Word w)) (j : List ℕ) (c : List (Word w)),
      a.length + b.length + j.length + c.length + r ≤ w →
      ∀ p pc, At p pc q →
        Run p (time w) ⟨pc, put x a vs, b, j, c⟩
          ⟨pc + q.length, put x a us, b, j, c⟩

namespace Block

variable {vs bs ds : List (Val Γ)}

lemma refl (vs : List (Val Γ)) : Block vs vs :=
  ⟨[], 0, fun _ => 0, ⟨0, fun _ _ => Nat.zero_le _⟩,
    fun _ _ _ _ _ _ _ _ _ _ => .nil _⟩

lemma trans (h : Block vs bs) (h' : Block bs ds) : Block vs ds := by
  obtain ⟨q, r, t, ht, hq⟩ := h
  obtain ⟨q', r', t', ht', hq'⟩ := h'
  refine ⟨q ++ q', r + r', _, ht.add ht', ?_⟩
  intro w x a b j c hw p pc hp
  rw [List.length_append, ← Nat.add_assoc]
  exact (hq w x a b j c (by omega) _ _ hp.split.1).then
    (hq' w x a b j c (by omega) _ _ hp.split.2)

lemma length_put (x : Γ w) (a) (vs) :
    (put x a vs).length = a.length + vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact congrArg Nat.succ ih

lemma put_append (x : Γ w) (a) (vs bs) :
    put x a (vs ++ bs) = put x (put x a bs) vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => exact congrArg (_ :: ·) ih

lemma append (h : Block vs bs) (ds) : Block (vs ++ ds) (bs ++ ds) := by
  obtain ⟨q, r, t, ht, hq⟩ := h
  refine ⟨q, ds.length + r, _, ht, ?_⟩
  intro w x a b j c hw p pc hp
  rw [put_append, put_append]
  exact hq w x _ b j c (by rw [length_put]; omega) _ _ hp

lemma pop_cons {α : Type} (x : α) (xs : List α) (h : xs.length < w) :
    pop w (x :: xs) = xs :=
  List.take_of_length_le (show xs.length ≤ w-1 by omega)

lemma cons (h : Block vs bs) (v) : Block (v :: vs) (v :: bs) := by
  obtain ⟨q, r, t, ht, hq⟩ := h
  refine ⟨([.hide] ++ q) ++ [.restore], vs.length + r + 1, _,
    (Fast.one.add ht).add Fast.one, ?_⟩
  intro w x a b j c hw p pc hp
  obtain ⟨hhq, hr⟩ := hp.split
  obtain ⟨hh, hbody⟩ := hhq.split
  have h₀ := (Run.nil (p := p) ⟨pc, put x a (v :: vs), b, j, c⟩).snoc (op := .hide) hh.fetch
  simp only [put, exec, pop_cons _ _ (show (put x a vs).length < w by rw [length_put]; omega)] at h₀
  have h₁ := h₀.then
    (hq w x a (v w x :: b) j c (by rw [List.length_cons]; omega) _ _ hbody)
  rw [List.length_append, ← Nat.add_assoc] at hr
  have h₂ := h₁.snoc (op := .restore) hr.fetch
  simp only [exec, pop_cons _ _ (show b.length < w by omega)] at h₂
  rw [List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
  exact h₂

lemma single (op : Op)
    (he : ∀ w (x : Γ w) a b j c pc, a.length + vs.length ≤ w →
      exec ⟨pc, put x a vs, b, j, c⟩ op = ⟨pc+1, put x a bs, b, j, c⟩) : Block vs bs := by
  refine ⟨[op], vs.length, _, Fast.one, ?_⟩
  intro w x a b j c hw p pc hp
  change Run _ _ _ ⟨pc+1, _, _, _, _⟩
  rw [← he w x a b j c pc (by omega)]
  exact (Run.nil _).snoc hp.fetch

lemma drop (x : Val Γ) : Block [x] [] := by
  refine single .drop ?_
  intro w y a b j c pc h
  simp only [put, exec, pop_cons _ _ (show a.length < w from h)]

lemma swap (x y : Val Γ) : Block [x,y] [y,x] := by
  refine single .swap ?_
  intro w z a b j c pc h
  change a.length + 2 ≤ w at h
  simp (disch := (try simp only [List.length_cons]); omega) only [put, exec, pop_cons]
  rfl

lemma copy {x} (hx : x ∈ vs) : Block vs (x :: vs) := by
  induction vs with
  | nil => simp at hx
  | cons y vs ih =>
    rcases List.mem_cons.mp hx with h|h
    · subst y
      exact single .dup (fun _ _ _ _ _ _ _ _ => rfl)
    · exact ((ih h).cons y).trans ((swap y x).append vs)

lemma shuffle (h : bs ⊆ vs) : Block vs bs := by
  induction bs with
  | nil =>
    clear h
    induction vs with
    | nil => exact refl _
    | cons x vs ih => exact ((drop x).append vs).trans ih
  | cons x bs ih =>
    exact (copy (h List.mem_cons_self)).trans
      ((ih (fun _ hy => h (List.mem_cons_of_mem _ hy))).cons x)

end Block

variable {n m : ℕ}

def vals (x : ∀ w, Γ w → Tuple w n) : List (Val Γ) :=
  List.ofFn fun i => (fun w g => x w g i)

lemma vals_succ (x : ∀ w, Γ w → Tuple w (n+1)) :
    vals x = (fun w g => x w g 0) :: vals (fun w g i => x w g i.succ) :=
  List.ofFn_succ

lemma vals_zero (x : ∀ w, Γ w → Tuple w 0) : vals x = [] :=
  List.ofFn_zero

lemma put_vals (x : ∀ w, Γ w → Tuple w n) (g : Γ w) (a) :
    put g a (vals x) = List.ofFn (x w g) ++ a := by
  induction n with
  | zero => rw [vals_zero, List.ofFn_zero]; rfl
  | succ n ih => rw [vals_succ, put, ih, List.ofFn_succ (f := x w g)]; rfl

/-- Can be compiled. -/
def Emits (f : Fn n m) :=
  ∀ {Γ : ℕ → Type} (x : ∀ w, Γ w → Tuple w n),
    Block (vals x) (vals fun w g => f w (x w g))

lemma Emits.loop {f : Fn n n} (hf : Emits f) : Emits (fun w => (f w)^[2^w]) := by
  intro Δ x
  obtain ⟨q, r, t, ht, hq⟩ := hf (Γ := fun w => Tuple w n) (fun _ y => y)
  refine ⟨([.enter] ++ q) ++ [.exit], r+2, _, Fast.one.add ((ht.add Fast.one).repeat), ?_⟩
  intro w z a b j c hw p pc hp
  obtain ⟨hen, hex⟩ := hp.split
  obtain ⟨he, hb⟩ := hen.split
  rw [List.length_append, ← Nat.add_assoc] at hex
  let N := 2^w
  let y k := (f w)^[k] (x w z)
  let ctr (k : ℕ) : Word w := Fin.ofNat _ k
  let A k := List.ofFn (y k) ++ a
  let back := pc+1
  let after := (back + q.length) + 1
  have inv (k : ℕ) (hk : k ≤ N) : Run p (1 + (t w + 1)*k)
      ⟨pc, A 0, b, j, c⟩
      (if k = N then ⟨after, A k, b, j, c⟩
       else ⟨back, A k, b, back :: j, ctr k :: c⟩) := by
    induction k with
    | zero =>
      rw [ite_eq_right (Nat.ne_of_lt (Nat.two_pow_pos w))]
      exact (Run.nil _).snoc (op := .enter) he.fetch
    | succ k ih =>
      have hi := ih (Nat.le_of_lt hk)
      rw [ite_eq_right (Nat.ne_of_lt hk)] at hi
      have body := hq w (y k) a b (back :: j) (ctr k :: c)
        (by simp only [List.length_cons]; omega) p back hb
      have ys : f w (y k) = y (k+1) := (Function.iterate_succ_apply' ..).symm
      rw [put_vals, put_vals, ys] at body
      have endStep := (hi.then body).snoc (op := .exit) hex.fetch
      have cs : top (ctr k :: c) + 1 = ctr (k+1) := by
        apply Fin.ext
        exact (Nat.add_mod k 1 N).symm
      have cz : ctr (k+1) = 0 ↔ k+1 = N := by
        rw [Fin.ext_iff]
        change (k+1) % N = 0 ↔ _
        rcases hk.eq_or_lt with h|h
        · rw [h, Nat.mod_self]; simp
        · rw [Nat.mod_eq_of_lt h]; omega
      simp only [exec, cs, cz, Block.pop_cons _ j (show j.length < w by omega),
        Block.pop_cons _ c (show c.length < w by omega)] at endStep
      rw [Nat.mul_succ, ← Nat.add_assoc, ← Nat.add_assoc]
      exact endStep
  have h := inv N le_rfl
  rw [ite_eq_left rfl] at h
  rw [put_vals, put_vals, List.length_append, List.length_append, ← Nat.add_assoc, ← Nat.add_assoc]
  exact h

lemma emits {f : Fn n m} (hf : Tiny f) : Emits f := by
  induction hf with
  | zero =>
    intro Δ x
    rw [vals_zero, vals_succ, vals_zero]
    exact Block.single .zero (fun _ _ _ _ _ _ _ _ => rfl)
  | succ =>
    intro Δ x
    simp only [vals_succ, vals_zero]
    refine Block.single .inc ?_
    intro w z a b j c pc h
    simp only [put, exec, Block.pop_cons _ a (show a.length < w from h)]
    rfl
  | mux =>
    intro Δ x
    simp only [vals_succ, vals_zero]
    refine Block.single .mux ?_
    intro w z a b j c pc h
    change a.length + 4 ≤ w at h
    simp (disch := (try simp only [List.length_cons]); omega) only [put, exec, Block.pop_cons]
    rfl
  | reindex r =>
    intro Δ x
    apply Block.shuffle
    intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    exact List.mem_ofFn.mpr ⟨r i, rfl⟩
  | comp _ _ hg hf => exact fun x => (hf x).trans (hg _)
  | cons _ _ hf hg =>
    intro Δ x
    have dup : Block (vals x) (vals x ++ vals x) :=
      Block.shuffle fun _ hv => (List.mem_append.mp hv).elim id id
    have h := hf x
    rw [vals_succ, vals_zero] at h
    rw [vals_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact (dup.trans (h.append _)).trans ((hg x).cons _)
  | iter _ ih => exact ih.loop

/-- Compile a Tiny function to a fixed program. The exact run time depends only
on width and has a simple exponential bound. -/
public theorem compile {f : Fn n m} (hf : Tiny f) :
    ∃ (p : Program) (time : ℕ → ℕ) (r d : ℕ), ∀ w ≥ r,
      p.length ≤ w ∧ time w ≤ (2^w)^d ∧
      ∀ x : Tuple w n, Run p (time w) (start (List.ofFn x))
        ⟨p.length, List.ofFn (f w x), [], [], []⟩ := by
  obtain ⟨p, r, time, ⟨d, hd⟩, h⟩ := emits hf (Γ := fun w => Tuple w n) (fun _ y => y)
  refine ⟨p, time, r + p.length + 1, d, fun w hw => ⟨by omega, hd w (by omega), fun x => ?_⟩⟩
  have run := h w x [] [] [] [] (by simp only [List.length_nil]; omega)
    p 0 (fun i hi => by rw [Nat.zero_add, List.getElem?_eq_getElem hi])
  rw [put_vals, put_vals, List.append_nil, List.append_nil, Nat.zero_add] at run
  exact run

end CPU
end

/-!
# Finite-state tape scans

A small library for proving a relabelling of the cells of a finite tape is
computable by two finite-state scans, uniformly over tape lengths.

Used to program a cellular automaton at a higher level: e.g., it will be
straightforward to prove one step of a word machine, such as incrementing the
word on top of the stack, is a scan map on the spine tape.
-/

@[expose] public section
noncomputable section

/-- Tapes indexed by scenarios (`Γ`); cells `0 .. n-1`. -/
structure Tapes (Γ : Type) where
  n : Γ → ℕ
  Symbol : Type
  symbol : Γ → ℕ → Symbol

variable {Γ α β ι : Type} {T : Tapes Γ}

/-- A pair of scanners over the symbol alphabet; `l` scans from left to right, `r`
right to left. `l i` etc. means state at cut just before cell i. -/
structure Scans (T : Tapes Γ) where
  L : Type
  R : Type
  [finL : Finite L]
  [finR : Finite R]
  l : Γ → ℕ → L
  r : Γ → ℕ → R
  left : L
  right : R
  push : T.Symbol → L → L
  pull : T.Symbol → R → R
  initL : ∀ g, l g 0 = left
  initR : ∀ g, r g (T.n g) = right
  stepL : ∀ g i, i < T.n g → l g (i+1) = push (T.symbol g i) (l g i)
  stepR : ∀ g i, i < T.n g → r g i = pull (T.symbol g i) (r g (i+1))

attribute [instance] Scans.finL Scans.finR

/-- A channel computable by a pair of finite-state scans. -/
def Read (T : Tapes Γ) (x : Γ → ℕ → α) : Prop :=
  ∃ (s : Scans T) (f : T.Symbol → s.L → s.R → α),
    ∀ g i, i < T.n g → f (T.symbol g i) (s.l g i) (s.r g (i+1)) = x g i

lemma Tapes.read (T : Tapes Γ) : Read T T.symbol :=
  ⟨{ L := Unit
     R := Unit
     l := fun _ _ => ()
     r := fun _ _ => ()
     left := ()
     right := ()
     push := fun _ _ => ()
     pull := fun _ _ => ()
     initL := fun _ => rfl
     initR := fun _ => rfl
     stepL := fun _ _ _ => rfl
     stepR := fun _ _ _ => rfl },
   fun a _ _ => a, fun _ _ _ => rfl⟩

namespace Read

variable {x : Γ → ℕ → α} {y : Γ → ℕ → β}

lemma via (hx : Read T x) (f : α → β) (h : ∀ g i, i < T.n g → f (x g i) = y g i) :
    Read T y := by
  obtain ⟨s, p, hp⟩ := hx
  exact ⟨s, fun a l r => f (p a l r),
    fun g i hi => (congrArg f (hp g i hi)).trans (h g i hi)⟩

lemma map (hx : Read T x) (f : α → β) : Read T (fun g i => f (x g i)) :=
  hx.via f (fun _ _ _ => rfl)

lemma const (a : α) : Read T (fun _ _ => a) := T.read.map (fun _ => a)

lemma congr (hx : Read T x) {x' : Γ → ℕ → α} (h : ∀ g i, i < T.n g → x g i = x' g i) :
    Read T x' := hx.via id h

lemma pi [Finite ι] {z : Γ → ℕ → ι → α} (hz : ∀ j, Read T (fun g i => z g i j)) :
    Read T z := by
  choose s p hp using hz
  let s' : Scans T := {
    L := ∀ j, (s j).L
    R := ∀ j, (s j).R
    l := fun g i j => (s j).l g i
    r := fun g i j => (s j).r g i
    left := fun j => (s j).left
    right := fun j => (s j).right
    push := fun a l j => (s j).push a (l j)
    pull := fun a r j => (s j).pull a (r j)
    initL := fun g => funext fun j => (s j).initL g
    initR := fun g => funext fun j => (s j).initR g
    stepL := fun g i hi => funext fun j => (s j).stepL g i hi
    stepR := fun g i hi => funext fun j => (s j).stepR g i hi
  }
  exact ⟨s', fun a l r j => p j a (l j) (r j), fun g i hi => funext fun j => hp j g i hi⟩

lemma pair (hx : Read T x) (hy : Read T y) : Read T (fun g i => (x g i, y g i)) := by
  obtain ⟨s, p, hp⟩ := hx
  obtain ⟨t, q, hq⟩ := hy
  let u : Scans T := {
    L := s.L × t.L
    R := s.R × t.R
    l := fun g i => (s.l g i, t.l g i)
    r := fun g i => (s.r g i, t.r g i)
    left := (s.left, t.left)
    right := (s.right, t.right)
    push := fun a l => (s.push a l.1, t.push a l.2)
    pull := fun a r => (s.pull a r.1, t.pull a r.2)
    initL := fun g => Prod.ext (s.initL g) (t.initL g)
    initR := fun g => Prod.ext (s.initR g) (t.initR g)
    stepL := fun g i hi => Prod.ext (s.stepL g i hi) (t.stepL g i hi)
    stepR := fun g i hi => Prod.ext (s.stepR g i hi) (t.stepR g i hi)
  }
  exact ⟨u, fun a l r => (p a l.1 r.1, q a l.2 r.2),
    fun g i hi => Prod.ext (hp g i hi) (hq g i hi)⟩

lemma select [Finite α] (hx : Read T x) {z : α → Γ → ℕ → β} (hz : ∀ a, Read T (z a)) :
    Read T (fun g i => z (x g i) g i) :=
  (hx.pair (pi (z := fun g i a => z a g i) hz)).map (fun (a, f) => f a)

/-- A forward accumulation over a readable channel is readable. Carry a table of
accumulators, one for each possible state of the right-to-left scanner. -/
lemma foldL [Finite β] (hx : Read T x) (b : β) (f : α → β → β)
    (h0 : ∀ g, y g 0 = b) (hs : ∀ g i, i < T.n g → y g (i+1) = f (x g i) (y g i)) :
    Read T y := by
  obtain ⟨s, p, hp⟩ := hx
  let tab (g : Γ) : ℕ → s.R → β :=
    Nat.rec (fun _ => b) fun i t r =>
      f (p (T.symbol g i) (s.l g i) r) (t (s.pull (T.symbol g i) r))
  let u : Scans T := { s with
    L := s.L × (s.R → β)
    finL := inferInstance
    l := fun g i => (s.l g i, tab g i)
    left := (s.left, fun _ => b)
    push := fun a l => (s.push a l.1, fun r => f (p a l.1 r) (l.2 (s.pull a r)))
    initL := fun g => Prod.ext (s.initL g) rfl
    stepL := fun g i hi => Prod.ext (s.stepL g i hi) rfl
  }
  have inv g i (hi : i ≤ T.n g) : tab g i (s.r g i) = y g i := by
    induction i with
    | zero => exact (h0 g).symm
    | succ i ih =>
      rw [hs g i hi, ← hp g i hi, ← ih (Nat.le_of_lt hi), s.stepR g i hi]
  refine ⟨u, fun a l r => l.2 (s.pull a r), fun g i hi => ?_⟩
  rw [← inv g i hi.le, s.stepR g i hi]

/-- Likewise for a backward accumulation. -/
lemma foldR [Finite β] (hx : Read T x) (y : Γ → ℕ → β) (b : β) (f : α → β → β)
    (h0 : ∀ g, y g (T.n g) = b) (hs : ∀ g i, i < T.n g → y g i = f (x g i) (y g (i+1))) :
    Read T (fun g i => y g (i+1)) := by
  obtain ⟨s, p, hp⟩ := hx
  let step g i (t : s.L → β) (l : s.L) :=
    f (p (T.symbol g i) l (s.r g (i+1))) (t (s.push (T.symbol g i) l))
  let go g : ℕ → s.L → β :=
    Nat.rec (fun _ => b) fun j => step g (T.n g - (j+1))
  let tab g i := go g (T.n g - i)
  have init g : tab g (T.n g) = fun _ => b := by
    unfold tab; rw [Nat.sub_self]; rfl
  have recu g i (hi : i < T.n g) : tab g i = step g i (tab g (i+1)) := by
    unfold tab
    let j := T.n g - (i+1)
    have E : T.n g - i = j+1 := by omega
    rw [E]
    exact congrArg (fun k => step g k (go g j)) (show T.n g - (j+1) = i by omega)
  let u : Scans T := { s with
    R := s.R × (s.L → β)
    finR := inferInstance
    r := fun g i => (s.r g i, tab g i)
    right := (s.right, fun _ => b)
    pull := fun a r => (s.pull a r.1, fun l => f (p a l r.1) (r.2 (s.push a l)))
    initR := fun g => Prod.ext (s.initR g) (init g)
    stepR := fun g i hi => Prod.ext (s.stepR g i hi) (recu g i hi)
  }
  have inv g i (hi : i ≤ T.n g) : tab g i (s.l g i) = y g i := by
    induction hi using Nat.decreasingInduction with
    | self => rw [init, h0]
    | of_succ i hi ih =>
      rw [recu g i hi, hs g i hi, ← hp g i hi, ← ih, s.stepL g i hi]
  refine ⟨u, fun a l r => r.2 (s.push a l), fun g i hi => ?_⟩
  show _ = y g (i+1)
  rw [← inv g _ hi, s.stepL g i hi]

lemma prev [Finite α] (hx : Read T x) (a : α) :
    Read T (fun g i => if i = 0 then a else x g (i-1)) :=
  hx.foldL a (fun z _ => z) (fun _ => ite_eq_left rfl) (fun _ _ _ => ite_eq_right (Nat.succ_ne_zero _))

lemma next [Finite α] (hx : Read T x) (a : α) :
    Read T (fun g i => if i+1 < T.n g then x g (i+1) else a) :=
  hx.foldR (fun g i => if i < T.n g then x g i else a) a (fun z _ => z)
    (fun _ => ite_eq_right (Nat.lt_irrefl _)) (fun _ _ hi => ite_eq_left hi)

variable {p : Γ → ℕ → Prop}

lemma before (hp : Read T p) : Read T (fun g i => ∀ j < i, p g j) :=
  hp.foldL True (fun u v => v ∧ u) (by simp)
    (fun _ _ _ => propext Nat.forall_lt_succ_right)

lemma after (hp : Read T p) : Read T (fun g i => ∀ j, i < j → j < T.n g → p g j) := by
  refine hp.foldR (fun g i => ∀ j, i ≤ j → j < T.n g → p g j) True And ?_ ?_
  · exact fun _ => eq_true (fun _ h h' => (h.not_gt h').elim)
  · intro g i hi
    apply propext
    exact ⟨fun h => ⟨h i le_rfl hi, fun j hij => h j (Nat.le_of_lt hij)⟩,
      fun h j hij hj => hij.eq_or_lt.elim (fun he => he ▸ h.1) (fun h' => h.2 j h' hj)⟩

lemma all (hp : Read T p) : Read T (fun g _ => ∀ i < T.n g, p g i) := by
  refine (hp.before.pair (hp.pair hp.after)).via (fun (a,b,c) => a ∧ b ∧ c) ?_
  intro g i hi
  apply propext
  constructor
  · intro h j hj
    rcases lt_trichotomy j i with l|e|r
    · exact h.1 j l
    · exact e.symm ▸ h.2.1
    · exact h.2.2 j r hj
  · exact fun h => ⟨fun _ hj => h _ (hj.trans hi), h _ hi, fun _ _ => h _⟩

lemma some (hp : Read T p) : Read T (fun g _ => ∃ i < T.n g, p g i) :=
  (hp.map Not).all.via Not (by simp)

lemma first : Read T (fun _ i => i = 0) :=
  (const False).before.congr (fun _ _ _ => propext
    ⟨fun h => Nat.eq_zero_of_not_pos (h 0), fun _ _ _ => by omega⟩)

lemma last : Read T (fun g i => i+1 = T.n g) :=
  (const False).after.congr (by
    intro g i hi
    apply propext
    exact ⟨fun h => Nat.le_antisymm hi (le_of_not_gt (h (i+1) (by omega))), fun _ _ _ _ => by omega⟩)

lemma of_eq [Finite α] [Nonempty α]
    (h : ∀ a, Read T (fun g i => x g i = a)) : Read T x := by
  have ht : Read T (fun g i a => x g i = a) := pi h
  exact ht.via Classical.epsilon fun g i _ =>
    (Classical.epsilon_spec (p := (x g i = ·)) ⟨_, rfl⟩).symm

lemma end_foldL [Finite β] (hx : Read T x) (y : Γ → ℕ → β) (b : β) (f : α → β → β)
    (h0 : ∀ g, y g 0 = b) (hs : ∀ g i, i < T.n g → y g (i+1) = f (x g i) (y g i)) :
    Read T y ∧ Read T (fun g _ => y g (T.n g)) := by
  have r := hx.foldL (y := y) b f h0 hs
  refine ⟨r, ?_⟩
  let : Nonempty β := ⟨b⟩
  refine of_eq fun c => ?_
  have r' : Read T (fun g i => y g (i+1)) :=
    (hx.pair r).via (fun (a,b) => f a b) (fun g i hi => (hs g i hi).symm)
  refine ((last.pair r').map (fun (l,b) => l ∧ b = c)).some.congr fun g i hi => ?_
  apply propext
  constructor
  · rintro ⟨j, _, e, h⟩
    exact e ▸ h
  · exact fun h => ⟨T.n g - 1, by omega, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

lemma branch {δ : Γ → Type} {p : Γ → Prop} [DecidablePred p]
    (hp : Read T (fun g _ => p g)) (f : ∀ g, δ g → ℕ → α)
    {l r : ∀ g, δ g}
    (hl : Read T (fun g => f g (l g))) (hr : Read T (fun g => f g (r g))) :
    Read T (fun g => f g (if p g then l g else r g)) := by
  classical
  refine (hp.pair (hl.pair hr)).via (fun (p,l,r) => if p then l else r) ?_
  intro g i hi
  by_cases h : p g <;> simp only [h, ite_true, ite_false]

end Read

/-! ### Registers along a marked lane -/

open Exec hiding Program

/-- Bit positions; position before cell i is `pos i`. -/
structure Lane (w : ℕ) where
  pos : ℕ → ℕ
  mark : ℕ → Bool

def ub (k j : ℕ) := decide (j < k)

def bit {w} (x : Word w) := x.val.testBit

@[simp] lemma ub_zero (j) : ub 0 j = false := by simp [ub]

@[simp] lemma bit_zero (w j) : bit (0 : Word w) j = false := Nat.zero_testBit _

def ofNat (w k : ℕ) : Word w := Fin.ofNat _ k

lemma ofNat_succ (w k) : ofNat w (k+1) = ofNat w k + 1 :=
  Fin.ext (Nat.add_mod ..)

namespace Lane

section
variable {w : ℕ}

def full (n) : Lane n := ⟨id, fun _ => true⟩

variable (l : Lane w)

def unary (k : ℕ) (i) := l.mark i && ub k (l.pos i)
def bin (x : Word w) (i) := l.mark i && bit x (l.pos i)

@[simp] lemma unary_zero (i) : l.unary 0 i = false := by simp [unary]
@[simp] lemma bin_zero (i) : l.bin 0 i = false := by simp [bin]

end

variable {w : Γ → ℕ}

structure OK (T : Tapes Γ) (l : ∀ g, Lane (w g)) : Prop where
  mark : Read T (fun g => (l g).mark)
  left (g) : (l g).pos 0 = 0
  right (g) : (l g).pos (T.n g) = w g
  lt (g i) : i < T.n g → (l g).mark i = true → (l g).pos i < w g
  step (g i) : i < T.n g → (l g).pos (i+1) = (l g).pos i + ((l g).mark i).toNat

lemma full_ok (T : Tapes Γ) : OK T (fun g => full (T.n g)) :=
  ⟨.const true, fun _ => rfl, fun _ => rfl, fun _ _ h _ => h, fun _ _ _ => rfl⟩

namespace OK

variable {l : ∀ g, Lane (w g)} (h : OK T l)

include h

lemma unary_zero : Read T (fun g => (l g).unary 0) :=
  (h.mark.map (fun _ => false)).congr (fun _ _ _ => (Lane.unary_zero ..).symm)

lemma bin_zero : Read T (fun g => (l g).bin 0) :=
  (h.mark.map (fun _ => false)).congr (fun _ _ _ => (Lane.bin_zero ..).symm)

lemma unary_succ {k : Γ → ℕ} (r : Read T (fun g => (l g).unary (k g))) :
    Read T (fun g => (l g).unary (k g + 1)) := by
  suffices a : Read T (fun g i => ub (k g + 1) ((l g).pos i)) from
    (h.mark.pair a).map fun (m,u) => m && u
  refine (h.mark.pair r).foldL true (fun (m,u) b => if m then u else b)
    (by simp [h.left, ub]) ?_
  intro g i hi
  rw [h.step g i hi, unary]
  cases (l g).mark i <;> simp [ub]

lemma here {k : Γ → ℕ} (r : Read T (fun g => (l g).unary (k g))) :
    Read T (fun g i => (l g).mark i = true ∧ (l g).pos i = k g) := by
  refine (r.pair (h.unary_succ r)).via (fun (u,v) => u = false ∧ v = true) ?_
  intro g i hi
  unfold unary ub
  cases (l g).mark i <;> simp
  omega

lemma fetch {k : Γ → ℕ} (r : Read T (fun g => (l g).unary (k g)))
    (p : Γ → Program) (len : ∀ g, (p g).length ≤ w g)
    (text : Read T (fun g i => if (l g).mark i then (p g)[(l g).pos i]? else none)) :
    Read T (fun g _ => (p g)[k g]?) := by
  classical
  let z g i := if k g < (l g).pos i then (p g)[k g]? else none
  have s := (text.pair (h.here r)).end_foldL z none
    (fun (o,e) b => if e then o else b) (by simp [z,h.left])
  have b : Read T (fun g _ => z g ((T.n g))) := by
    refine (s ?_).2
    intro g i hi
    unfold z
    rw [h.step g i hi]
    cases (l g).mark i
    · simp
    · by_cases e : (l g).pos i = k g
      · simp [e]
      · simp [e, show k g < (l g).pos i + 1 ↔ k g < (l g).pos i by omega]
  refine b.congr fun g i _ => ?_
  unfold z
  rw [h.right]
  split
  · rfl
  · exact (List.getElem?_eq_none (by have := len g; omega)).symm

variable {x y : ∀ g, Word (w g)}

lemma carry (a : Read T (fun g => (l g).bin (x g)))
    (b : Read T (fun g => (l g).bin (y g))) :
    Read T (fun g i => BitVec.carry ((l g).pos i) ⟨x g⟩ ⟨y g⟩ true) ∧
    Read T (fun g _ => BitVec.carry (w g) ⟨x g⟩ ⟨y g⟩ true) := by
  simpa only [h.right] using
    (h.mark.pair (a.pair b)).end_foldL
      (fun g i => BitVec.carry ((l g).pos i) ⟨x g⟩ ⟨y g⟩ true) true
      (fun (m,u,v) c => if m then u.atLeastTwo v c else c) (by simp [h.left])
      (by
        intro g i hi
        rw [h.step g i hi]
        unfold bin
        cases (l g).mark i
        · rfl
        · simpa [bit] using BitVec.carry_succ ((l g).pos i) ⟨x g⟩ ⟨y g⟩ true)

lemma inc (a : Read T (fun g => (l g).bin (x g))) :
    Read T (fun g => (l g).bin (x g + 1)) := by
  refine (h.mark.pair (a.pair (h.carry a h.bin_zero).1)).via
    (fun (m,u,c) => m && (u ^^ c)) ?_
  intro g i hi
  unfold bin
  cases e : (l g).mark i
  · rfl
  simp only [Bool.true_and]
  have v := BitVec.getLsbD_add_add_bool (h.lt g i hi e) ⟨x g⟩ 0#(w g) true
  rw [BitVec.add_zero, BitVec.getLsbD_zero, Bool.false_xor] at v
  rw [show 0#(w g) = BitVec.ofFin 0 by ext; simp,
    show BitVec.setWidth (w g) (BitVec.ofBool true) = 1 from BitVec.eq_of_toNat_eq (by simp)] at v
  exact v.symm

lemma ofNat (k : ℕ) : Read T (fun g => (l g).bin (ofNat _ k)) := by
  induction k with
  | zero => simpa [SmoothBranching.CA.ofNat] using h.bin_zero
  | succ k ih => simpa only [ofNat_succ] using h.inc ih

lemma compare (a : Read T (fun g => (l g).bin (x g)))
    (b : Read T (fun g => (l g).bin (y g))) :
    Read T (fun g _ => x g < y g) := by
  let z g := ~~~BitVec.ofFin (y g)
  have bz : Read T (fun g => (l g).bin (z g).toFin) := by
    refine (h.mark.pair b).via (fun (m,u) => m && !u) ?_
    intro g i hi
    unfold bin
    cases e : (l g).mark i
    · rfl
    simp only [Bool.true_and]
    change _ = (~~~BitVec.ofFin (y g)).getLsbD _
    rw [BitVec.getLsbD_not, decide_eq_true (h.lt g i hi e), Bool.true_and]
    rfl
  refine (h.carry a bz).2.via (fun c => (!c) = true) ?_
  intro g _ _
  change ((!BitVec.carry _ _ (~~~BitVec.ofFin (y g)) true) = true) = _
  rw [← BitVec.ult_eq_not_carry, BitVec.ult_eq_decide, decide_eq_true_eq]
  rfl

lemma equal (a : Read T (fun g => (l g).bin (x g)))
    (b : Read T (fun g => (l g).bin (y g))) :
    Read T (fun g _ => x g = y g) := by
  refine ((h.compare a b).pair (h.compare b a)).via (fun (p,q) => ¬q ∧ ¬p) ?_
  intro g _ _
  simp only [not_lt, ← le_antisymm_iff]

end OK
end Lane

/-! ### Workspace

A square: w rows times w columns; columns numbered from the right.
Marks are at column zero. Store a stack with depth-k entry in column k:
the top w entries in all, with bit j stored at row j. -/

namespace Work

section
variable (w : ℕ)

def col (i) := w - (i%w + 1)

def area (i : ℕ) := decide (i/w < w)

def row : Lane w :=
  ⟨fun i => min (i/w) w, fun i => area w i && decide (col w i = 0)⟩

lemma area_iff (hw : 0 < w) (i) :
    area w i = true ↔ i < w*w := by
  simp [area, Nat.div_lt_iff_lt_mul hw]

lemma pos {i} (a : area w i = true) : (row w).pos i = i/w :=
  min_eq_left (le_of_lt (of_decide_eq_true a))

lemma mark (i) :
    (row w).mark i = true ↔ area w i = true ∧ col w i = 0 := by
  simp [row]

lemma within {i} (c : col w i ≠ 0) :
    (i+1)/w = i/w ∧ col w (i+1) + 1 = col w i := by
  unfold col at *
  have e : (i+1)%w = i%w + 1 :=
    (Nat.mod_add_mod ..).symm.trans (Nat.mod_eq_of_lt (by omega))
  simp only [Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
  split <;> omega

lemma boundary {i} (hw : 0 < w) (c : col w i = 0) :
    (i+1)/w = i/w + 1 ∧ col w (i+1) = w - 1 := by
  have := Nat.mod_lt i hw
  unfold col at *
  have e : (i+1)%w = 0 := by
    rw [← Nat.mod_add_mod, show i%w+1 = w by omega, Nat.mod_self]
  simp only [Nat.succ_div, Nat.dvd_iff_mod_eq_zero]
  split <;> omega

/-- Layout of a stack. -/
def stack [Zero α] (b : α → ℕ → Bool) (s : List α) (i : ℕ) :=
  area w i && b ((s[col w i]?).getD 0) (i/w)

lemma nil [Zero α] (b : α → ℕ → Bool) (z : ∀ j, b 0 j = false) (i) :
    stack w b [] i = false := by simp [stack, z]

end

structure OK (T : Tapes Γ) (w : Γ → ℕ) : Prop where
  positive (g) : 0 < w g
  fit (g) : w g * w g ≤ T.n g
  area : Read T (fun g => area (w g))
  marks : Read T (fun g => (row (w g)).mark)

namespace OK

variable {w : Γ → ℕ} (h : OK T w)
include h

lemma lane : Lane.OK T (fun g => row (w g)) := by
  refine ⟨h.marks, by simp [row], ?_, ?_, ?_⟩
  · exact fun g => min_eq_right ((Nat.le_div_iff_mul_le (h.positive g)).mpr (h.fit g))
  · intro g i _ m
    exact lt_of_le_of_lt (min_le_left ..) (of_decide_eq_true ((mark ..).mp m).1)
  · intro g i _
    by_cases c : col (w g) i = 0
    · by_cases hi : i / w g < w g <;>
        simp [row, Work.area, c, (boundary _ (h.positive g) c).1, hi] <;> omega
    · simp [row, c, (within _ c).1]

variable {A : Γ → Type} [∀ g, Zero (A g)]
variable {b : ∀ g, A g → ℕ → Bool} {s : ∀ g, List (A g)}

lemma top (r : Read T (fun g => stack (w g) (b g) (s g))) :
    Read T (fun g i => (row (w g)).mark i &&
      b g (CPU.top (s g)) ((row (w g)).pos i)) := by
  refine (h.marks.pair r).via (fun x => x.1 && x.2) ?_
  intro g i _
  cases e : (row (w g)).mark i
  · rfl
  obtain ⟨a,c⟩ := (mark ..).mp e
  rw [stack, a, c, pos _ a]
  cases s g <;> rfl

lemma push (r : Read T (fun g => stack (w g) (b g) (s g)))
    {x : ∀ g, A g}
    (u : Read T (fun g i => (row (w g)).mark i && b g (x g) ((row (w g)).pos i))) :
    Read T (fun g => stack (w g) (b g) (x g :: s g)) := by
  refine (h.area.pair (h.marks.pair (u.pair (r.next false)))).via
    (fun (a,m,t,n) => a && if m then t else n) ?_
  intro g i _
  unfold stack
  cases a : Work.area (w g) i
  · rfl
  cases m : (row (w g)).mark i
  · have z : col (w g) i ≠ 0 := fun e =>
      Bool.false_ne_true (m.symm.trans ((mark ..).mpr ⟨a,e⟩))
    obtain ⟨d,c⟩ := within _ z
    have a' : Work.area (w g) (i+1) = true := by
      simpa only [Work.area, d] using a
    have hi := ((area_iff _ (h.positive g) _).mp a').trans_le (h.fit g)
    simp [hi, a', d, ← c]
  · simp [((mark ..).mp m).2, pos _ a]

lemma pop (r : Read T (fun g => stack (w g) (b g) (s g)))
    (z : ∀ g j, b g 0 j = false) :
    Read T (fun g => stack (w g) (b g) (CPU.pop (w g) (s g))) := by
  refine (h.area.pair ((h.marks.pair r).prev (true,false))).via
    (fun (a,m,t) => a && !m && t) ?_
  intro g i _
  unfold stack CPU.pop
  rw [List.getElem?_take, List.getElem?_tail]
  cases a : Work.area (w g) i
  · simp
  cases i with
  | zero => simp [col, z]
  | succ i =>
    have p := h.positive g
    have a' := (area_iff _ p i).mpr (Nat.lt_of_succ_lt ((area_iff _ p _).mp a))
    cases m : (row (w g)).mark i
    · obtain ⟨d,c⟩ := within _ (i := i)
        (fun e => Bool.false_ne_true (m.symm.trans ((mark ..).mpr ⟨a',e⟩)))
      have ci : col (w g) (i+1) < w g - 1 := by
        have : col (w g) i < w g := by unfold col; omega
        omega
      simp [ci, c, d, a', m]
    · simp [m, (boundary _ p ((mark ..).mp m).2).2, z]

variable {v : ∀ g, List (Word (w g))}

lemma topW (r : Read T (fun g => stack (w g) bit (v g))) :
    Read T (fun g => (row (w g)).bin (CPU.top (v g))) :=
  h.top r

lemma pushW (r : Read T (fun g => stack (w g) bit (v g)))
    {x : ∀ g, Word (w g)} (u : Read T (fun g => (row (w g)).bin (x g))) :
    Read T (fun g => stack (w g) bit (x g :: v g)) :=
  h.push (x := x) r u

lemma popW (r : Read T (fun g => stack (w g) bit (v g))) :
    Read T (fun g => stack (w g) bit (CPU.pop (w g) (v g))) :=
  h.pop r (fun _ => bit_zero _)

end OK
end Work

/-! ### Machine steps as scans -/

namespace CPU
open Work

/-- Each cell stores five bits of the word-machine state. -/
structure Bits where
  pc : Bool
  a : Bool
  b : Bool
  back : Bool
  count : Bool
deriving Fintype

def Bits.clear : Bits := ⟨false, false, false, false, false⟩

def bits {w} (s : CPU w) (i : ℕ) : Bits :=
  ⟨(row w).unary s.pc i,
   stack w bit s.a i,
   stack w bit s.b i,
   stack w ub s.back i,
   stack w bit s.count i⟩

lemma bits_clear (w i) : bits (start (w := w) []) i = Bits.clear := by
  simp [bits, start, Bits.clear, Work.nil _ _ (bit_zero w), Work.nil _ _ ub_zero]

variable {w : Γ → ℕ}

abbrev Can (T : Tapes Γ) (s : ∀ g, CPU (w g)) := Read T (fun g => (s g).bits)

namespace Can

lemma clear : Can T (fun g => start (w := w g) []) :=
  (Read.const Bits.clear).congr (fun _ _ _ => (bits_clear ..).symm)

lemma mk {p : Γ → ℕ} {a b c : ∀ g, List (Word (w g))} {j : Γ → List ℕ}
    (hp : Read T (fun g => (row (w g)).unary (p g)))
    (ha : Read T (fun g => stack (w g) bit (a g)))
    (hb : Read T (fun g => stack (w g) bit (b g)))
    (hj : Read T (fun g => stack (w g) ub (j g)))
    (hc : Read T (fun g => stack (w g) bit (c g))) :
    Can T (w := w) (fun g => ⟨p g, a g, b g, j g, c g⟩) :=
  (hp.pair ((ha.pair hb).pair (hj.pair hc))).map fun (p,(a,b),j,c) => (⟨p,a,b,j,c⟩ : Bits)

variable (h : Work.OK T w)
include h

lemma load {n} (x : ∀ g, Tuple (w g) n)
    (hx : ∀ j, Read T (fun g => (row (w g)).bin (x g j))) :
    Can T (fun g => start (List.ofFn (x g))) := by
  have a0 : Read T (fun g => stack (w g) (@bit (w g)) []) :=
    (Read.const false).congr fun g _ _ => (Work.nil _ _ (bit_zero (w g)) _).symm
  have j0 : Read T (fun g => stack (w g) ub []) :=
    (Read.const false).congr fun _ _ _ => (Work.nil _ _ ub_zero _).symm
  refine mk h.lane.unary_zero ?_ a0 j0 a0
  induction n with
  | zero => simp only [List.ofFn_zero]; exact a0
  | succ n ih =>
    simp only [List.ofFn_succ]
    exact h.pushW (ih (fun g j => x g j.succ) (fun j => hx j.succ)) (hx 0)

variable {s : ∀ g, CPU (w g)} (r : Can T s)
include r

omit h in
lemma pc : Read T (fun g => (row (w g)).unary (s g).pc) := r.map Bits.pc

omit h in
lemma a : Read T (fun g => stack (w g) bit (s g).a) := r.map Bits.a

lemma top : Read T (fun g => (row (w g)).bin (top (s g).a)) := h.topW r.a

lemma fetch (p : Γ → Program) (len : ∀ g, (p g).length ≤ w g)
    (text : Read T (fun g i => if (row (w g)).mark i then
      (p g)[(row (w g)).pos i]? else none)) :
    Read T (fun g _ => (p g)[(s g).pc]?) :=
  h.lane.fetch r.pc p len text

lemma exec (o : Op) : Can T (fun g => (s g).exec o) := by
  have ha := r.a
  have hb : Read T (fun g => stack (w g) bit (s g).b) := r.map Bits.b
  have hj : Read T (fun g => stack (w g) ub (s g).back) := r.map Bits.back
  have hc : Read T (fun g => stack (w g) bit (s g).count) := r.map Bits.count
  have pc' := h.lane.unary_succ r.pc
  have a1 := h.popW ha
  have a2 := h.popW a1
  have ta := h.topW ha
  cases o with
  | drop => exact mk pc' a1 hb hj hc
  | dup => exact mk pc' (h.pushW ha ta) hb hj hc
  | swap => exact mk pc' (h.pushW (h.pushW a2 ta) (h.topW a1)) hb hj hc
  | hide => exact mk pc' a1 (h.pushW hb ta) hj hc
  | restore => exact mk pc' (h.pushW ha (h.topW hb)) (h.popW hb) hj hc
  | zero => exact mk pc' (h.pushW ha h.lane.bin_zero) hb hj hc
  | inc => exact mk pc' (h.pushW a1 (h.lane.inc ta)) hb hj hc
  | mux =>
    have a3 := h.popW a2
    have t := (h.lane.compare ta (h.topW a1)).branch (fun g => (row (w g)).bin)
      (h.topW a2) (h.topW a3)
    exact mk pc' (h.pushW (h.popW a3) t) hb hj hc
  | enter =>
    exact mk pc' ha hb
      (h.push (x := fun g => (s g).pc + 1) hj pc') (h.pushW hc h.lane.bin_zero)
  | exit =>
    have tc := h.lane.inc (h.topW hc)
    have tj : Read T (fun g => (row (w g)).unary (CPU.top (s g).back)) := h.top hj
    have c1 := h.popW hc
    exact (h.lane.equal tc h.lane.bin_zero).branch (fun g => @bits (w g))
      (mk pc' ha hb (h.pop hj (fun _ => ub_zero)) c1)
      (mk tj ha hb hj (h.pushW c1 tc))

end Can

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CA

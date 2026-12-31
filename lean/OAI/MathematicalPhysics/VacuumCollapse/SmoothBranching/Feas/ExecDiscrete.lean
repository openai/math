module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Exec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Levels

/-!
# Workloads and exact execution

Base module for the finite computation in V (Vm–s, with applications
throughout C). The calculation will be a `Tiny` program, not written out:
we use a logical relation.

An **active row** is an instance where we want to compute something, e.g.
an integer or a real sample (within some tolerance). A **workload** W is
a set of active rows, with program inputs for each. We work over the
ultrapower (see `Ultra`), where the workload is internal. The program,
too, is internal; its description will have to be standard relative to an
earlier stage, prior to the large year indices on which we run the program.

Here `Runs M W x` means exact execution: *one* program computing the word
`x`, over the workload, in model `M` specifying the stages and scales.
The iteration rule `walk_all` (also `walk_to`, `Runs.loop`) is key.
A hypothesis about a step with variable input is phrased in terms of
executability over **refinements** `V ⊒[M] W` that can discard some rows
and have more inputs. This is also how to say e.g. that the outputs of a
given function, on executable inputs, are executable.

Subtlety: how can we ensure *uniform* execution over possible inputs, e.g.
when iterating a state transition? We might have designed refinements that
can fork, replacing a row by a family of rows. This would demand reindexing.
For a leaner logical relation we use a trick **within the definition of
`Runs`**: allowing execution to fail on a finite (i.e., hyperfinite)
exceptional set of row indices. A diagonalization (`tail_diagonal`) then
works. The convention only affects extraction of actual programs at the end
(where one can just have repeated queries); it is invisible in the lemmas on
`Runs` and its uses — correctness properties of outputs will be everywhere.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped FilterAll

open Exec Ultra Filter

/-! ## Rows -/

/-- Instance-implicit argument for families over rows, inside a `[UIdx]`.
The phantom index is to enable synthesis of a whole `[Point]` (below). -/
class Query (_i : UIdx) where
  row : ℕ
  deriving Nonempty

/-- Variables depend on row, with the argument instance-implicit, continuing
the convention of `Ultra`. -/
abbrev Var (α : Sort*) := [i : UIdx] → [Query i] → α

/-- To look at one row: introduce a `[Point]`, then use the usual
`Ultra` idioms. For example, `Here W (x ≤ y)` amounts to
`∀ [Point], Active W → Ev (x ≤ y)` (`here_iff`). -/
abbrev Point := [i : UIdx] → Query i

structure Job (i : UIdx) where
  active : [Query i] → Prop
  inputs : [Query i] → ℕ → ℕ

abbrev Work := [i : UIdx] → Job i

/-- Uniformly in the workload. -/
def Here (W : Work) (p : Var Prop) : Prop :=
  Ev (∀ [Query inferInstance], W.active → p)

def Active (W : Work) [Point] : Prop :=
  Ev W.active

theorem here_iff {W : Work} {p : Var Prop} :
    Here W p ↔ ∀ [Point], Active W → Ev p :=
  ev_forall'.trans (forall_congr' fun _ => ev_imp)

alias ⟨Here.ev, Here.of⟩ := here_iff

/-- Term for proving `Here W p` by an internal proof at a query. As in
`filter_all`, refer to `Ev` hypotheses as `¡h`. Refer to `Here`
hypotheses as `¿h`. No nesting. -/
scoped syntax "here_all " term : term

/-- Refer to a `Here` fact; see `here_all`. -/
scoped syntax:arg (name := via) "¿" term:max : term

open Lean in
macro_rules
  | `(here_all $b) => do
    let hp := mkIdent (← MonadQuotation.addMacroScope `active)
    let b ← b.raw.replaceM fun stx => do
      if stx.isOfKind ``via then
        let proof : Term := ⟨stx[1]⟩
        return some (← `(((¡($proof)) $hp)))
      else return none
    `(filter_all _ => fun $hp => $(⟨b⟩))

variable {W : Work} {p q : Var Prop}

theorem Here.of_all (hp : ∀ [i : UIdx] [Query i], p) : Here W p :=
  here_all hp

theorem Here.map (hp : Here W p)
    (h : ∀ [i : UIdx] [Query i], p → q) : Here W q :=
  here_all h ¿hp

theorem Here.and (hp : Here W p) (hq : Here W q) : Here W (p ∧ q) :=
  here_all ⟨¿hp, ¿hq⟩

theorem Here.left (h : Here W (p ∧ q)) : Here W p :=
  here_all (¿h).1

theorem Here.right (h : Here W (p ∧ q)) : Here W q :=
  here_all (¿h).2

theorem Here.of_ev {p : Hy Prop} (hp : Ev p) : Here W p :=
  here_all ¡hp

theorem here_exists {α : Type*} [Nonempty α] {p : Var (α → Prop)} :
    Here W (∃ x, p x) ↔ ∃ x : Var α, Here W (p x) :=
  ⟨fun h => ⟨Classical.epsilon p, here_all Classical.epsilon_spec ¿h⟩,
   fun ⟨x, hx⟩ => here_all ⟨x, ¿hx⟩⟩

/-! ## Model and refinements -/

/-- Specifies stage, scales and mode.
Normally programs must be standard at the given stage. Year-size parameter
`index` must be infinite even relative to this stage (on all rows).
There is also an option to allow *all* programs (`full`); this mode will be
useful to infer coherence of results by the same arguments. -/
structure Model where
  stage : ℕ
  full : Bool
  index : Var ℕ
  late : ∀ c : Hy ℕ, Std stage c → Ev (∀ [Query inferInstance], c < index)

def Model.base (M : Model) : Var ℕ := 2 ^ M.index
def Model.width (M : Model) : Var ℕ := M.base ^ 8
def Model.cap (M : Model) : Var ℕ := 2 ^ M.width

def Allows (M : Model) {α : Type} (x : Hy α) : Prop :=
  M.full = false → Std M.stage x

theorem Allows.const {M : Model} {α : Type} (x : α) : Allows M x :=
  fun _ => Std.const x

theorem Allows.app {M : Model} {α β : Type} {f : Hy (α → β)} {x : Hy α}
    (hf : Allows M f) (hx : Allows M x) : Allows M (f x) :=
  fun h => (hf h).app (hx h)

/-- A refinement can restrict the set of active rows and prepend new inputs. -/
def Ref (M : Model) (V W : Work) : Prop :=
  Here V W.active ∧
  ∃ n : Hy ℕ, Allows M n ∧ Here V (∀ j, V.inputs (n + j) = W.inputs j)

scoped notation:50 V " ⊒[" M "] " W:50 => Ref M V W

variable {M : Model} {U V : Work}

theorem Here.mono (h : Here W p) (f : V ⊒[M] W) : Here V p :=
  filter_all _ => fun hv => (¡h) ((¡f.1) hv)

theorem Active.up [Point] (h : Active V) (f : V ⊒[M] W) : Active W :=
  f.1.ev h

private theorem ref_of_same (ha : Here V W.active) (he : Here V (V.inputs = W.inputs)) :
    V ⊒[M] W :=
  ⟨ha, 0, Allows.const 0, here_all fun j => by rw [Nat.zero_add, ¿he]⟩

theorem Ref.rfl : W ⊒[M] W :=
  ref_of_same (filter_all _ => fun h => h) (here_all Eq.refl _)

theorem Ref.trans (f : U ⊒[M] V) (g : V ⊒[M] W) : U ⊒[M] W := by
  refine ⟨g.1.mono f, ?_⟩
  obtain ⟨n, hn, en⟩ := f.2
  obtain ⟨k, hk, ek⟩ := g.2
  refine ⟨n + k, ((Allows.const (· + ·)).app hn).app hk, ?_⟩
  exact here_all fun j => by rw [Nat.add_assoc, ¿en, ¿(ek.mono f)]

/-- Keep just the active rows satisfying `p`. -/
def cut (W : Work) (p : Var Prop) : Work :=
  ⟨W.active ∧ p, W.inputs⟩

theorem Ref.cut (p : Var Prop) : cut W p ⊒[M] W :=
  ref_of_same (filter_all _ => fun h => h.1) (here_all Eq.refl _)

theorem here_cut (p : Var Prop) : Here (cut W p) p :=
  filter_all _ => fun h => h.2

theorem Here.uncut (h : Here (cut W p) q) : Here W (p → q) :=
  filter_all _ => fun hw hp => (¡h) ⟨hw, hp⟩

abbrev row : Var ℕ := Query.row inferInstance

/-- Cofinitely in the row index, inside the ultrapower. -/
def Tail (W : Work) (p : Var Prop) : Prop :=
  ∃ k : Hy ℕ, Here W (k ≤ row → p)

/--
Exact execution of words. Bound pointwise; program correctness cofinitely.
This cofinite convention is to allow uniformization from arbitrary refinements.
-/
def Runs (M : Model) (W : Work) (x : Var ℕ) : Prop :=
  Here W (x < M.cap) ∧
  ∃ s : Hy Program, Allows M s ∧ Tail W (s.run M.width W.inputs = x)

theorem Here.tail (h : Here W p) : Tail W p :=
  ⟨0, here_all fun _ => ¿h⟩

theorem Tail.mono (h : Tail W p) (f : V ⊒[M] W) : Tail V p := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, h.mono f⟩

theorem Tail.mp (h : Tail W p) (g : Here W (p → q)) : Tail W q := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, here_all fun r => (¿g) ((¿h) r)⟩

theorem Tail.and (h : Tail W p) (g : Tail W q) : Tail W (p ∧ q) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨l, g⟩ := g
  exact ⟨max k l, here_all fun r => ⟨(¿h) (le_of_max_le_left r), (¿g) (le_of_max_le_right r)⟩⟩

theorem Tail.uncut (h : Tail (cut W p) q) : Tail W (p → q) := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, here_all fun r hp => (¿h.uncut) hp r⟩

namespace Runs

variable {x y : Var ℕ}

theorem bound (h : Runs M W x) : Here W (x < M.cap) :=
  h.1

theorem congr (h : Runs M W x) (he : Here W (x = y)) : Runs M W y := by
  obtain ⟨hb, s, hs, h⟩ := h
  exact ⟨here_all lt_of_le_of_lt (¿he).ge ¿hb, s, hs, h.mp (here_all fun hx => hx.trans ¿he)⟩

theorem mono (h : Runs M W x) (f : V ⊒[M] W) : Runs M V x := by
  obtain ⟨n, hn, e⟩ := f.2
  obtain ⟨hb, s, hs, h⟩ := h
  refine ⟨hb.mono f, Program.drop n s, ((Allows.const Program.drop).app hn).app hs, ?_⟩
  apply (h.mono f).mp
  exact here_all fun hx => by rw [Program.run_drop, funext ¿e, hx]

theorem of_program {s : Hy Program} (hs : Allows M s)
    (h : Here W (s.run M.width W.inputs = x)) : Runs M W x :=
  ⟨here_all lt_of_le_of_lt (¿h).ge (Program.bound ..), s, hs, h.tail⟩

theorem zero : Runs M W 0 :=
  of_program (Allows.const Program.zero) (here_all Program.run_zero ..)

theorem var_mod (i : ℕ) : Runs M W (W.inputs i % M.cap) :=
  of_program (Allows.const (Program.var i)) (here_all Program.run_var ..)

theorem lit_mod {c : Hy ℕ} (hc : Allows M c) : Runs M W (c % M.cap) :=
  of_program ((Allows.const Program.lit).app hc) (here_all Program.run_lit ..)

private theorem succ_bound : Here W ((x + 1) % M.cap < M.cap) :=
  here_all Nat.mod_lt _ (Nat.two_pow_pos _)

theorem succ_mod (h : Runs M W x) : Runs M W ((x + 1) % M.cap) := by
  obtain ⟨-, s, hs, h⟩ := h
  refine ⟨succ_bound, Program.succ s, (Allows.const _).app hs, h.mp ?_⟩
  exact here_all fun hx => by rw [Program.run_succ, hx]; rfl

/-- Glue results when branching on an executable comparison. -/
theorem branch_lt {z : Var ℕ} (hx : Runs M W x) (hy : Runs M W y)
    (h : Runs M (cut W (x < y)) z) (g : Runs M (cut W (¬x < y)) z) : Runs M W z := by
  obtain ⟨-, p, hp, hx⟩ := hx
  obtain ⟨-, q, hq, hy⟩ := hy
  obtain ⟨bt, t, ht, h⟩ := h
  obtain ⟨be, e, he, g⟩ := g
  refine ⟨?_, Program.mux p q t e, ((((Allows.const _).app hp).app hq).app ht).app he, ?_⟩
  · exact here_all Classical.byCases ¿bt.uncut ¿be.uncut
  · apply ((hx.and hy).and (h.uncut.and g.uncut)).mp
    exact here_all fun H => by
      rw [Program.run_mux, H.1.1, H.1.2]
      split
      · exact H.2.1 ‹_›
      · exact H.2.2 ‹_›

theorem ite_lt {a b : Var ℕ} (hx : Runs M W x) (hy : Runs M W y)
    (ha : Runs M W a) (hb : Runs M W b) : Runs M W (if x < y then a else b) :=
  hx.branch_lt hy
    ((ha.mono (.cut _)).congr (here_all (ite_eq_left ¿(here_cut _)).symm))
    ((hb.mono (.cut _)).congr (here_all (ite_eq_right ¿(here_cut _)).symm))

end Runs

/-! ## Uniformity trick -/

/-- To arrange for a choice on the basis of the rows that is sufficiently
generic against countably many programs, schedule counterexamples on an
increasing sequence of rows, as far as possible. -/
private theorem diagonal {α β : Type} [Nonempty α] [Nonempty β] [Countable β]
    (good : ℕ → β → α → Prop) :
    ∃ f : ℕ → α, ∀ b k, (∀ j ≥ k, good j b (f j)) → ∃ l, ∀ j ≥ l, ∀ x, good j b x := by
  let a : α := Classical.ofNonempty
  obtain ⟨tests, covers⟩ := exists_surjective_nat (β × ℕ)
  let ok (t : β × ℕ) (u v : ℕ × α) : Prop :=
    u.1 < v.1 ∧ t.2 ≤ v.1 ∧ (good v.1 t.1 v.2 → ∃ l, ∀ j ≥ l, ∀ x, good j t.1 x)
  have step t u : ∃ v, ok t u v := by
    let l := max (u.1 + 1) t.2
    by_cases h : ∀ j ≥ l, ∀ x, good j t.1 x
    · exact ⟨⟨l, a⟩, Nat.le_max_left .., le_max_right .., fun _ => ⟨l, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, x, hx⟩ := h
      exact ⟨⟨j, x⟩, (le_max_left ..).trans hj, (le_max_right ..).trans hj, fun h => (hx h).elim⟩
  let seq := walk (0, a) (fun i u => (step (tests i) u).choose)
  have h i : ok (tests i) (seq i) (seq (i + 1)) := (step ..).choose_spec
  have hs : StrictMono (fun i => (seq i).1) := strictMono_nat_of_lt_succ fun i => (h i).1
  refine ⟨Function.extend (fun i => (seq i).1) (fun i => (seq i).2) (fun _ => a), ?_⟩
  intro b k hk
  obtain ⟨i, e⟩ := covers (b, k)
  specialize h i
  rw [e] at h
  apply h.2.2
  specialize hk _ h.2.1
  rw [hs.injective.extend_apply] at hk
  exact hk

/-- A query that diagonalizes against all codes on tails, yielding uniform
correctness of any code correct on it. -/
private theorem tail_diagonal {α β : Type} [Nonempty α] [Nonempty β] [Countable β]
    (W : Work) (good : Var (β → α → Prop)) :
    ∃ x : Var α, ∀ b : Hy β, Tail W (good b x) → Tail W (∀ y, good b y) := by
  let diag [i : UIdx] := diagonal fun j b x =>
    letI : Query i := ⟨j⟩
    W.active → good b x
  refine ⟨diag.choose row, ?_⟩
  rintro b ⟨k, h⟩
  refine (ev_exists (P := fun l : ℕ =>
    ∀ [Query inferInstance], W.active → l ≤ row → ∀ y, good b y)).mp ?_
  filter_upwards [h] with i hi
  obtain ⟨l, hl⟩ := diag.choose_spec b k (fun j hj => fun hw => @hi ⟨j⟩ hw hj)
  exact ⟨l, fun hw hr y => hl row hr y hw⟩

theorem here_forall {α : Type*} [Nonempty α] {p : Var (α → Prop)} :
    Here W (∀ x, p x) ↔ ∀ x : Var α, Here W (p x) := by
  refine ⟨fun h x => here_all (¿h) x, fun g => ?_⟩
  exact here_all Classical.byContradiction (fun h =>
    Classical.epsilon_spec (not_forall.mp h) ¿(g (Classical.epsilon (fun x => ¬p x))))

/-! ## Iteration -/

section

variable (P : Var (ℕ → ℕ → Prop)) (R : Var (ℕ → ℕ → ℕ → Prop))

/-- A step lemma on refinements gives a transition, compliant on eligible
inputs everywhere, which is (up to finite errors in rows) uniform in its
two word arguments. -/
theorem step_uniform
    (step : ∀ ⦃V⦄, V ⊒[M] W → ∀ i x : Var ℕ, Runs M V i → Runs M V x → Here V (P i x) →
      ∃ y : Var ℕ, Runs M V y ∧ Here V (R i x y)) :
    ∃ f : Var (ℕ → ℕ → ℕ),
      Here W (∀ i x, f i x < M.cap ∧ (i < M.cap → x < M.cap → P i x → R i x (f i x))) ∧
      ∃ s : Hy Program, Allows M s ∧
        Tail W (∀ i x, s.run M.width (push i (push x W.inputs)) = f i x) := by
  let A : Var ((ℕ × ℕ) → Prop) :=
    fun z => z.1 < M.cap ∧ z.2 < M.cap ∧ P z.1 z.2
  let ok : Var ((ℕ × ℕ) → ℕ → Prop) :=
    fun z y => y < M.cap ∧ (A z → R z.1 z.2 y)
  let run : Var (Program → (ℕ × ℕ) → ℕ) :=
    fun s z => s.run M.width (push z.1 (push z.2 W.inputs))
  classical
  have use (z : Var (ℕ × ℕ)) :
      Here W (∃ y, ok z y) ∧ ∃ s : Hy Program, Allows M s ∧ Tail W (ok z (run s z)) := by
    let V : Work := ⟨W.active ∧ A z, push z.1 (push z.2 W.inputs)⟩
    have e : V ⊒[M] W :=
      ⟨filter_all _ => fun hv => hv.1, 2, Allows.const 2,
        here_all fun j => by rw [Nat.add_comm]; rfl⟩
    have a : Here V (A z) := filter_all _ => fun hv => hv.2
    have i : Runs M V z.1 := (Runs.var_mod 0).congr (here_all Nat.mod_eq_of_lt (¿a).1)
    have x : Runs M V z.2 := (Runs.var_mod 1).congr (here_all Nat.mod_eq_of_lt (¿a).2.1)
    obtain ⟨y, ⟨b, s, hs, k, h⟩, r⟩ := step e z.1 z.2 i x (here_all (¿a).2.2)
    constructor
    · exact filter_all _ => fun hw =>
        if ha : A z then ⟨y, (¡b) ⟨hw, ha⟩, fun _ => (¡r) ⟨hw, ha⟩⟩
        else ⟨0, Nat.two_pow_pos _, fun ha' => (ha ha').elim⟩
    · refine ⟨s, hs, k, ?_⟩
      exact filter_all _ => fun hw hr =>
        ⟨Program.bound .., fun ha => by
          have he : run s z = y := (¡h) ⟨hw, ha⟩ hr
          rw [he]
          exact (¡r) ⟨hw, ha⟩⟩
  have total : Here W (∀ z, ∃ y, ok z y) :=
    here_forall.mpr (fun z => (use z).1)
  have : Nonempty Program := ⟨Program.zero⟩
  obtain ⟨z, hz⟩ := tail_diagonal W (fun s z => ok z (run s z))
  obtain ⟨s, hs, t⟩ := (use z).2
  let f : Var ((ℕ × ℕ) → ℕ) :=
    fun z => if ok z (run s z) then run s z else Classical.epsilon (ok z)
  refine ⟨fun i x => f (i, x), ?_, s, hs, (hz s t).mp ?_⟩
  · exact here_all fun i x => by
      have h : ok (i, x) (f (i, x)) := by
        dsimp only [f]
        split
        · assumption
        · exact Classical.epsilon_spec ((¿total) _)
      exact ⟨h.1, fun hi hx hp => h.2 ⟨hi, hx, hp⟩⟩
  · exact here_all fun h i x => (ite_eq_left (h (i, x))).symm

/--
Nondeterministic iteration for a full-word traversal. The precondition
`P` and transition `R` can depend on unobservable data.

To apply `walk_all`, show that at any refinement of the workload, when
the current iteration `i` and state `x` are executable and satisfy `P`,
some executable successor via `R` exists.

The theorem gives a trajectory, following `R` when `P` holds. Only the
final state need be executable. Usually a correctness proof by induction
(now in ordinary mathematics; no programs involved) will verify `P` along
the trajectory and that its end is a desired output.
-/
theorem walk_all {start : Var ℕ} (h : Runs M W start)
    (step : ∀ ⦃V⦄, V ⊒[M] W → ∀ i x : Var ℕ, Runs M V i → Runs M V x → Here V (P i x) →
      ∃ y : Var ℕ, Runs M V y ∧ Here V (R i x y)) :
    ∃ x : Var (ℕ → ℕ), Runs M W (x M.cap) ∧
      Here W (x 0 = start ∧ ∀ i < M.cap, P i (x i) → R i (x i) (x (i + 1))) := by
  obtain ⟨f, hf, s, hs, ts⟩ := step_uniform P R step
  let x : Var (ℕ → ℕ) := walk start f
  have bound : Here W (∀ i, x i < M.cap) := here_all fun
    | 0 => ¿h.bound
    | i + 1 => ((¿hf) i (x i)).1
  obtain ⟨-, t, ht, tt⟩ := h
  refine ⟨x, ⟨here_all (¿bound) _, Program.scan t s, ((Allows.const _).app ht).app hs, ?_⟩, ?_⟩
  · apply (ts.and tt).mp
    exact here_all fun g => by
      have ef := funext fun i => funext (g.1 i)
      rw [Program.run_scan, ef, g.2]
      rfl
  · exact here_all ⟨rfl, fun i hi => ((¿hf) i _).2 hi ((¿bound) i)⟩

/-- `walk_all` up to an executable length. -/
theorem walk_to {n start : Var ℕ} (hn : Runs M W n) (h : Runs M W start)
    (step : ∀ ⦃V⦄, V ⊒[M] W → ∀ i x : Var ℕ, Runs M V i → Runs M V x →
      Here V (i < n) → Here V (P i x) →
      ∃ y : Var ℕ, Runs M V y ∧ Here V (R i x y)) :
    ∃ x : Var (ℕ → ℕ), Runs M W (x n) ∧
      Here W (x 0 = start ∧ ∀ i < n, P i (x i) → R i (x i) (x (i + 1))) := by
  obtain ⟨x, rx, hx⟩ := walk_all (fun i a => i < n → P i a)
    (fun i a b => (i < n → R i a b) ∧ (n ≤ i → b = a)) h (by
      intro V e i a ri ra hp
      have c : cut V (i < n) ⊒[M] V := .cut _
      obtain ⟨b, rb, hb⟩ := step (c.trans e) i a (ri.mono c) (ra.mono c) (here_cut _)
        (here_all (¿(hp.mono c)) ¿(here_cut _))
      refine ⟨if i < n then b else a, ri.branch_lt (hn.mono e) ?_ ?_, ?_⟩
      · exact rb.congr (here_all (ite_eq_left ¿(here_cut _)).symm)
      · exact (ra.mono (.cut _)).congr (here_all (ite_eq_right ¿(here_cut _)).symm)
      · exact here_all ⟨fun hi => by dsimp only; rw [ite_eq_left hi]; exact (¿hb.uncut) hi,
          fun hi => ite_eq_right (not_lt.mpr hi)⟩)
  refine ⟨x, rx.congr ?_, here_all ⟨(¿hx).1, fun i hi hp =>
    ((¿hx).2 i (lt_trans hi ¿hn.bound) (fun _ => hp)).1 hi⟩⟩
  exact here_all by
    suffices ∀ j, n ≤ j → j ≤ M.cap → x j = x n from this M.cap (¿hn.bound).le le_rfl
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; rfl
    | succ j hj ih =>
      intro hk
      exact (((¿hx).2 j hk (fun h => (not_lt.mpr hj h).elim)).2 hj).trans (ih (Nat.le_of_lt hk))

end

namespace Runs

/-- Iterate a deterministic update. The update need only be executable
when given the actual previous iterand. -/
theorem loop {n : Var ℕ} (hn : Runs M W n) (x : Var (ℕ → ℕ))
    (start : Runs M W (x 0))
    (step : ∀ ⦃V⦄, V ⊒[M] W → ∀ i : Var ℕ, Runs M V i → Here V (i < n) →
      Runs M V (x i) → Runs M V (x (i + 1))) :
    Runs M W (x n) := by
  obtain ⟨z, hz, h⟩ := walk_to (fun i a => a = x i) (fun i _ b => b = x (i + 1)) hn start
    (fun _ e i _ hi ha hil he =>
      ⟨_, step e i hi hil (ha.congr he), here_all rfl⟩)
  apply hz.congr
  exact here_all by
    suffices ∀ i ≤ n, z i = x i from this _ le_rfl
    intro i
    induction i with
    | zero => exact fun _ => (¿h).1
    | succ i ih => exact fun hi => (¿h).2 i hi (ih (Nat.le_of_lt hi))

end Runs

/-! ## Arithmetic -/

/-- Facts without an active-row hypothesis. -/
def Across (p : Var Prop) : Prop := Ev (∀ [Query inferInstance], p)

theorem Across.here {p : Var Prop} (h : Across p) : Here W p :=
  here_all ¡h

namespace Model

theorem base_lt_width (M : Model) : Across (M.base < M.width) := by
  filter_upwards [M.late 0 (Std.const _)] with i hi
  intro q
  have h : 1 < M.base := Nat.one_lt_two_pow (Nat.ne_zero_of_lt hi)
  exact (Nat.pow_one _).symm.trans_lt (Nat.pow_lt_pow_right h (by decide))

theorem constant_lt_cap (M : Model) {c : Hy ℕ} (hc : Std M.stage c) :
    Across (c < M.cap) :=
  filter_all _ =>
    lt_trans (¡(M.late c hc))
      (lt_trans Nat.lt_two_pow_self (lt_trans (¡M.base_lt_width) Nat.lt_two_pow_self))

end Model

variable {x y : Var ℕ}

namespace Runs

theorem of_mod (h : Runs M W (x % M.cap)) (hx : Here W (x < M.cap)) :
    Runs M W x :=
  h.congr (here_all Nat.mod_eq_of_lt ¿hx)

theorem std {c : Hy ℕ} (hc : Std M.stage c) : Runs M W c :=
  (lit_mod (fun _ => hc)).of_mod (M.constant_lt_cap hc).here

theorem const (n : ℕ) : Runs M W n :=
  std (Std.const n)

theorem one : Runs M W 1 := const _

theorem last : Runs M W (M.cap - 1) := by
  obtain ⟨x, hx, h⟩ := walk_all (W := W) (fun _ _ => True)
    (fun i _ y => y = i) (M := M) zero (fun _ _ _ _ hi _ _ => ⟨_, hi, here_all rfl⟩)
  apply hx.congr
  exact here_all by
    have pos : 0 < M.cap := Nat.two_pow_pos _
    simpa only [Nat.sub_add_cancel pos] using (¿h).2 _ (Nat.sub_lt pos Nat.one_pos) trivial

end Runs

open scoped Classical in
def bitval (p : Prop) : ℕ := if p then 1 else 0

private theorem bitval_eq_one (p : Prop) : bitval p = 1 ↔ p := by
  simp [bitval]

/-- Executable decision. -/
def Flag (M : Model) (W : Work) (p : Var Prop) : Prop :=
  Runs M W (bitval p)

namespace Flag

theorem bit (h : Flag M W p) : Runs M W (bitval p) := h

theorem mono (h : Flag M W p) (e : V ⊒[M] W) : Flag M V p :=
  h.bit.mono e

theorem congr (h : Flag M W p) (eq : Here W (p ↔ q)) : Flag M W q :=
  h.bit.congr (here_all congrArg bitval (propext ¿eq))

private theorem cut_mono (imp : Here W (p → q)) :
    cut W p ⊒[M] cut W q :=
  ref_of_same (filter_all _ => fun h => ⟨h.1, (¡imp) h.1 h.2⟩) (here_all rfl)

theorem branch (h : Flag M W p) (t : Runs M (cut W p) x) (f : Runs M (cut W (¬p)) x) :
    Runs M W x := by
  have iff_bit (a : Prop) : 0 < bitval a ↔ a := by by_cases ha : a <;> simp [bitval, ha]
  exact Runs.zero.branch_lt h.bit
    (t.mono (cut_mono (here_all (iff_bit _).mp)))
    (f.mono (cut_mono (here_all mt (iff_bit _).mpr)))

theorem ite [∀ [i : UIdx] [Query i], Decidable p]
    (h : Flag M W p) (t : Runs M W x) (f : Runs M W y) :
    Runs M W (if p then x else y) :=
  h.branch
    ((t.mono (.cut _)).congr (here_all (ite_eq_left ¿(here_cut _)).symm))
    ((f.mono (.cut _)).congr (here_all (ite_eq_right ¿(here_cut _)).symm))

theorem of_here (hp : Here W p) : Flag M W p :=
  Runs.one.congr (here_all ((bitval_eq_one _).mpr ¿hp).symm)

theorem of_not (hp : Here W (¬p)) : Flag M W p :=
  Runs.zero.congr (here_all by simp [bitval, ¿hp])

theorem not (h : Flag M W p) : Flag M W (¬p) :=
  h.branch (of_not (here_all not_not_intro ¿(here_cut _))) (of_here (here_cut _))

theorem and (h : Flag M W p) (g : Flag M W q) : Flag M W (p ∧ q) :=
  h.branch
    ((g.mono (.cut _)).congr (here_all ⟨fun b => ⟨¿(here_cut _), b⟩, And.right⟩))
    (of_not (here_all fun h => (¿(here_cut _)) h.left))

theorem or (h : Flag M W p) (g : Flag M W q) : Flag M W (p ∨ q) :=
  (h.not.and g.not).not.congr (here_all (not_congr not_or.symm).trans not_not)

end Flag

namespace Runs

theorem lt (hx : Runs M W x) (hy : Runs M W y) : Flag M W (x < y) :=
  hx.branch_lt hy (Flag.of_here (here_cut _)) (Flag.of_not (here_cut _))

theorem le (hx : Runs M W x) (hy : Runs M W y) : Flag M W (x ≤ y) :=
  (hy.lt hx).not.congr (here_all not_lt)

theorem eq (hx : Runs M W x) (hy : Runs M W y) : Flag M W (x = y) :=
  ((hx.le hy).and (hy.le hx)).congr (here_all le_antisymm_iff.symm)

theorem min (hx : Runs M W x) (hy : Runs M W y) : Runs M W (min x y) :=
  ((hx.le hy).ite hx hy).congr (here_all (min_def ..).symm)

theorem max (hx : Runs M W x) (hy : Runs M W y) : Runs M W (max x y) :=
  ((hx.le hy).ite hy hx).congr (here_all (max_def ..).symm)

theorem succ (hx : Runs M W x) (h : Here W (x + 1 < M.cap)) : Runs M W (x + 1) :=
  hx.succ_mod.of_mod h

theorem add_mod (hx : Runs M W x) (hy : Runs M W y) : Runs M W ((x + y) % M.cap) :=
  hy.loop (fun i => (x + i) % M.cap)
    (hx.congr (here_all (Nat.mod_eq_of_lt ¿hx.bound).symm))
    (fun _ _ _ _ _ r => r.succ_mod.congr (here_all Nat.mod_add_mod ..))

theorem add (hx : Runs M W x) (hy : Runs M W y) (h : Here W (x + y < M.cap)) :
    Runs M W (x + y) :=
  (hx.add_mod hy).of_mod h

theorem pred (hx : Runs M W x) : Runs M W (x - 1) :=
  hx.loop (fun i => i - 1) zero (fun _ _ _ hi _ _ => hi)

theorem sub (hx : Runs M W x) (hy : Runs M W y) : Runs M W (x - y) :=
  hy.loop (fun i => x - i) hx
    (fun _ _ _ _ _ r => r.pred.congr (here_all Nat.sub_sub ..))

theorem mul_mod (hx : Runs M W x) (hy : Runs M W y) : Runs M W ((x * y) % M.cap) :=
  hy.loop (fun i => (x * i) % M.cap)
    (zero.congr (here_all (Nat.zero_mod _).symm))
    (fun _ e _ _ _ r => (r.add_mod (hx.mono e)).congr (here_all Nat.mod_add_mod ..))

theorem mul (hx : Runs M W x) (hy : Runs M W y) (h : Here W (x * y < M.cap)) :
    Runs M W (x * y) :=
  (hx.mul_mod hy).of_mod h

theorem pow_mod (hx : Runs M W x) (hy : Runs M W y) : Runs M W ((x ^ y) % M.cap) :=
  hy.loop (fun i => (x ^ i) % M.cap)
    (lit_mod (Allows.const 1))
    (fun _ e _ _ _ r => (r.mul_mod (hx.mono e)).congr (here_all Nat.mod_mul_mod ..))

theorem pow (hx : Runs M W x) (hy : Runs M W y) (h : Here W (x ^ y < M.cap)) :
    Runs M W (x ^ y) :=
  (hx.pow_mod hy).of_mod h

private theorem mod_succ (i n : ℕ) :
    (if i % n + 1 = n then 0 else i % n + 1) = (i + 1) % n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← Nat.mod_add_mod]
    have lt := Nat.mod_lt i (Nat.zero_lt_succ n)
    split
    · rename_i h
      rw [h, Nat.mod_self]
    · exact (Nat.mod_eq_of_lt (lt_of_le_of_ne lt ‹_›)).symm

theorem mod (hx : Runs M W x) (hy : Runs M W y) : Runs M W (x % y) := by
  apply hx.loop (fun i => i % y) (zero.congr (here_all (Nat.zero_mod _).symm))
  intro V e i _ hil r
  have h : Here V (i % y + 1 < M.cap) :=
    here_all lt_of_le_of_lt (Nat.add_le_add_right (Nat.mod_le ..) 1)
      (lt_of_le_of_lt ¿hil ¿(hx.mono e).bound)
  have s := r.succ h
  exact ((s.eq (hy.mono e)).ite zero s).congr (here_all mod_succ ..)

theorem dvd (hx : Runs M W x) (hy : Runs M W y) : Flag M W (x ∣ y) :=
  ((hy.mod hx).eq zero).congr (here_all Nat.dvd_iff_mod_eq_zero.symm)

theorem div (hx : Runs M W x) (hy : Runs M W y) : Runs M W (x / y) := by
  apply hx.loop (fun i => i / y) (zero.congr (here_all (Nat.zero_div _).symm))
  intro V e i hi hil r
  have h : Here V (i + 1 < M.cap) :=
    here_all lt_of_le_of_lt ¿hil ¿(hx.mono e).bound
  apply (r.add_mod (((hy.mono e).dvd (hi.succ h)).ite one zero)).congr
  exact here_all by
    dsimp only
    rw [← Nat.succ_div]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self ..) ¿h)

end Runs

/-! ## Search -/

/-- Tolerant search: if there is a `good` result, we get an `ok` result.
To test an executable candidate, it suffices to compute a flag guaranteed
positive when the candidate is good, and negative if it's not even OK. -/
theorem search (good ok : Var (ℕ → Prop))
    (test : ∀ ⦃V⦄, V ⊒[M] W → ∀ i : Var ℕ, Runs M V i →
      ∃ p : Var Prop, Flag M V p ∧ Here V ((good i → p) ∧ (p → ok i))) :
    ∃ i : Var ℕ, Runs M W i ∧ Here W ((∃ j < M.cap, good j) → ok i) := by
  obtain ⟨x, hx, h⟩ := walk_all (M := M) (W := W) (fun _ _ => True)
      (fun i a b => good i ∨ ok a → ok b) Runs.zero (by
        intro V e i a hi ha _
        obtain ⟨p, hp, s⟩ := test e i hi
        classical
        refine ⟨if p then i else a, hp.ite hi ha, ?_⟩
        exact here_all by
          dsimp only
          split
          · exact fun _ => (¿s).2 ‹_›
          · exact fun h => h.resolve_left (mt (¿s).1 ‹_›))
  refine ⟨_, hx, ?_⟩
  exact here_all by
    rintro ⟨j, hj, g⟩
    suffices ∀ k, j + 1 ≤ k → k ≤ M.cap → ok (x k) from this _ hj le_rfl
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => (¿h).2 j hj trivial (.inl g)
    | succ k _ ih =>
      exact fun l => (¿h).2 k l trivial (.inr (ih (Nat.le_of_lt l)))

theorem search_exact (good : Var (ℕ → Prop))
    (test : ∀ ⦃V⦄, V ⊒[M] W → ∀ i : Var ℕ, Runs M V i → Flag M V (good i)) :
    ∃ i : Var ℕ, Runs M W i ∧ Here W ((∃ j < M.cap, good j) → good i) :=
  search good good (fun _ e i hi => ⟨good i, test e i hi, here_all ⟨id, id⟩⟩)

/-- Decisions with one more existential word quantifier. -/
theorem Flag.ex (good : Var (ℕ → Prop))
    (test : ∀ ⦃V⦄, V ⊒[M] W → ∀ i : Var ℕ, Runs M V i → Flag M V (good i)) :
    Flag M W (∃ j < M.cap, good j) := by
  obtain ⟨i, hi, h⟩ := search_exact good test
  exact (test .rfl i hi).congr (here_all ⟨fun g => ⟨i, ¿hi.bound, g⟩, ¿h⟩)

theorem Runs.by_eq (bound : Here W (x < M.cap))
    (test : ∀ ⦃V⦄, V ⊒[M] W → ∀ i : Var ℕ, Runs M V i → Flag M V (x = i)) :
    Runs M W x := by
  obtain ⟨i, hi, h⟩ := search_exact (fun i => x = i) test
  exact hi.congr (here_all ((¿h) ⟨x, ¿bound, rfl⟩).symm)

namespace Runs

private theorem div_two_mod (x i b : ℕ) (hx : x < 2 ^ b) :
    x / (2 ^ i % 2 ^ b) = x / 2 ^ i := by
  rcases lt_or_ge i b with h | h
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
  · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ h), Nat.div_zero,
        Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))]

theorem div_two_pow (hx : Runs M W x) (hy : Runs M W y) : Runs M W (x / 2 ^ y) :=
  (hx.div ((Runs.const 2).pow_mod hy)).congr (here_all div_two_mod _ _ _ ¿hx.bound)

private theorem log2_iff (x i : ℕ) :
    (x / 2 ^ i = 1 ∨ x = 0 ∧ i = 0) ↔ x.log2 = i := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [eq_comm]
  rw [Nat.log2_eq_iff h]
  have pos := Nat.two_pow_pos i
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ i) 2, ← Nat.div_lt_iff_lt_mul pos]
  have : 1 ≤ x / 2 ^ i ↔ 2 ^ i ≤ x := by rw [Nat.le_div_iff_mul_le pos, Nat.one_mul]
  rw [← this]
  omega

theorem log2 (hx : Runs M W x) : Runs M W x.log2 := by
  apply by_eq (here_all lt_of_le_of_lt (Nat.log2_le_self _) ¿hx.bound)
  intro V e i hi
  have h := hx.mono e
  exact (((h.div_two_pow hi).eq one).or ((h.eq zero).and (hi.eq zero))).congr
    (here_all log2_iff ..)

private theorem log_pred (w : ℕ) (h : 0 < w) :
    (2 ^ w - 1).log2 + 1 = w := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt h)
  have h0 : 2 ^ (i + 1) - 1 ≠ 0 :=
    Nat.ne_zero_of_lt (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.succ_ne_zero _)))
  exact congrArg Nat.succ ((Nat.log2_eq_iff h0).mpr
    ⟨Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self i)),
     Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos⟩)

theorem width : Runs M W M.width :=
  last.log2.succ_mod.congr (here_all by
    dsimp only [Model.cap]
    have h : 0 < M.width := Nat.pow_pos (Nat.two_pow_pos _)
    rw [log_pred _ h, Nat.mod_eq_of_lt Nat.lt_two_pow_self])

theorem index : Runs M W M.index :=
  (width.log2.div (const 8)).congr (here_all by
    dsimp only [Model.width, Model.base]
    rw [← Nat.pow_mul, Nat.log2_two_pow, Nat.mul_div_cancel _ (by decide)])

theorem base : Runs M W M.base :=
  (const 2).pow index
    (here_all lt_trans ¿M.base_lt_width.here Nat.lt_two_pow_self)

end Runs

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas

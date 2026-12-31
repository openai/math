module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.PrimitiveRecursion
public import Mathlib.Computability.TuringDegree
public import Mathlib.Computability.RE
public import Mathlib.Analysis.Real.Sqrt

/-!
# Oracle computation

Theory of `CE` and `Comp` on discrete types, including jump, and comparison
with mathlib's predicates (through `recursiveIn_iff`: partial recursive in an
oracle iff graph relatively c.e.). The primitive-recursive-check definition
of `CE` gives us direct access to finite prefixes queried and is also useful
for the limit lemma.

Also real computability `RealComp`, lower (`Leo`) and upper semicomputability,
effective approximations and arithmetic, cut oracles (`RealComp.cut_iff`).
`orac` handles arithmetic syntax here too (division/inversion only with
constant denominator), as well as strict comparison as a c.e. predicate.
Hints for constant reals should use domain `Unit`.

Automation: `orac [hints]`.
Hints are unary (uncurried), e.g. `hp : CE o (Function.uncurry p)`. The
tactic can use this to prove `CE o (fun x => p (f x) (g x))` by proving
`Comp o f` and `Comp o g`; it can lift `Dec` results to `CE`, and
`Primrec` / `PrimrecPred` results as well. For the oracle itself, provide
`Comp.refl o` as a hint. Expressions using `Function.uncurry`, λ, let
are fine; avoid pattern matching. Heads must match syntactically after some
normalization; e.g., write natural addition with `+`, not `Nat.add`.

If you hit “expected a property; got ...” on a hypothesis hint such as
an induction hypothesis, try `orac [id ih]` (forces MVar instantiation).
Examples below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness

set_option autoImplicit false

public section
open scoped Orac

section
open Extensions

open Encodable

variable {o o' : Oracle}
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

@[simp]
theorem answers_length (o : Oracle) (n : ℕ) : (answers o n).length = n := by
  simp [answers]

theorem answers_take {m n : ℕ} (h : m ≤ n) :
    (answers o n).take m = answers o m := by
  simp only [answers, ← List.map_take, List.take_range, min_eq_left h]

namespace CE

variable {p q : α → Prop}

theorem of_eq (hp : CE o p) (h : ∀ a, p a ↔ q a) : CE o q :=
  (show p = q by funext a; exact propext (h a)) ▸ hp

theorem of_primrec (hp : PrimrecPred p) : CE o p :=
  ⟨fun x => p x.1, hp.comp .fst, fun _ => exists_const _ |>.symm⟩

@[orac_rule]
theorem const (p : Prop) : CE o (fun _ : α => p) :=
  of_primrec (.const _)

theorem comp_primrec {f : β → α} (hp : CE o p) (hf : Primrec f) :
    CE o (fun b => p (f b)) := by
  obtain ⟨r, hr, h⟩ := hp
  exact ⟨fun x => r (f x.1, x.2), hr.comp ((hf.comp .fst).pair .snd), fun b => h (f b)⟩

/-- As in CE, but using a monotone test. -/
theorem normal (hp : CE o p) :
    ∃ r : α × List ℕ → Prop, PrimrecPred r ∧
      (∀ a, p a ↔ ∃ n, r (a, answers o n)) ∧
      ∀ a, Monotone fun n => r (a, answers o n) := by
  obtain ⟨s, hs, h⟩ := hp
  let r := fun x : α × List ℕ => ∃ n ≤ x.2.length, s (x.1, x.2.take n)
  have hr (a n) : r (a, answers o n) ↔ ∃ m ≤ n, s (a, answers o m) := by
    simp only [r, answers_length]
    exact exists_congr fun m => and_congr_right fun h => by rw [answers_take h]
  refine ⟨r, by unfold r; primrec [hs], fun a => ?_, ?_⟩
  · simp only [hr, h]
    exact ⟨fun ⟨m, e⟩ => ⟨m, m, le_rfl, e⟩, fun ⟨_, m, _, e⟩ => ⟨m, e⟩⟩
  · intro a i j hij e
    obtain ⟨m, hm, em⟩ := (hr _ _).mp e
    exact (hr _ _).mpr ⟨m, le_trans hm hij, em⟩

@[orac_rule]
theorem or (hp : CE o p) (hq : CE o q) : CE o (fun a => p a ∨ q a) := by
  obtain ⟨r, hr, h₁⟩ := hp
  obtain ⟨s, hs, h₂⟩ := hq
  exact ⟨_, hr.or hs, fun a => by simp only [h₁, h₂, exists_or]⟩

@[orac_rule]
theorem and (hp : CE o p) (hq : CE o q) : CE o (fun a => p a ∧ q a) := by
  obtain ⟨r, hr, h₁, mr⟩ := hp.normal
  obtain ⟨s, hs, h₂, ms⟩ := hq.normal
  refine ⟨_, hr.and hs, fun a => ?_⟩
  simp only [h₁, h₂]
  constructor
  · rintro ⟨⟨n, hn⟩, m, hm⟩
    exact ⟨max n m, mr a (le_max_left ..) hn, ms a (le_max_right ..) hm⟩
  · rintro ⟨n, h, k⟩; exact ⟨⟨n, h⟩, ⟨n, k⟩⟩

@[orac_rule]
theorem ex {r : α → β → Prop} (h : CE o (Function.uncurry r)) :
    CE o (fun a => ∃ b, r a b) := by
  cases isEmpty_or_nonempty β
  · exact (const False).of_eq fun a => by simp
  obtain ⟨d⟩ := ‹Nonempty β›
  obtain ⟨s, hs, hx, ms⟩ := h.normal
  refine ⟨fun x => ∃ k ≤ x.2.length, s ((x.1, (decode k).getD d), x.2),
    by primrec [hs], fun a => ?_⟩
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := (hx (a, b)).mp hb
    refine ⟨max (encode b) n, encode b, by simp, ?_⟩
    simpa only [encodek, Option.getD_some] using ms (a, b) (le_max_right (encode b) n) hn
  · rintro ⟨n, k, -, e⟩
    exact ⟨_, (hx (a, _)).mpr ⟨n, e⟩⟩

@[orac_bridge]
theorem comp {f : β → α} (hp : CE o p) (hf : Comp o f) :
    CE o (fun b => p (f b)) :=
  (ex (r := fun b a => f b = a ∧ p a) (and hf (hp.comp_primrec .snd))).of_eq fun _ => by simp

end CE

namespace Comp

variable {f g : α → β}

theorem graph (hf : Comp o f) : CE o (fun x : α × β => f x.1 = x.2) := hf

theorem of_eq (hf : Comp o f) (h : ∀ a, f a = g a) : Comp o g :=
  (show f = g from funext h) ▸ hf

theorem of_primrec (hf : Primrec f) : Comp o f :=
  CE.of_primrec (Primrec.eq.comp (hf.comp .fst) .snd)

@[orac_rule] theorem id : Comp o (@id α) := of_primrec .id

@[orac_rule] theorem const (b : β) : Comp o (fun _ : α => b) := of_primrec (.const b)

@[orac_bridge]
theorem comp {g : γ → α} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun c => f (g c)) := by
  refine CE.of_eq (p := fun x => ∃ a, g x.1 = a ∧ f a = x.2) (CE.ex ?_) (by simp)
  exact (hg.graph.comp_primrec ((Primrec.fst.comp .fst).pair .snd)).and
    (hf.graph.comp_primrec (Primrec.snd.pair (Primrec.snd.comp .fst)))

@[orac_bridge]
theorem primrec_comp {g : γ → α} (hf : Primrec f) (hg : Comp o g) :
    Comp o (fun c => f (g c)) :=
  (of_primrec hf).comp hg

@[orac_rule]
theorem pair {g : α → γ} (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun a => (f a, g a)) :=
  CE.of_eq (p := fun x => f x.1 = x.2.1 ∧ g x.1 = x.2.2)
    ((hf.graph.comp_primrec (Primrec.fst.pair (Primrec.fst.comp .snd))).and
      (hg.graph.comp_primrec (Primrec.fst.pair (Primrec.snd.comp .snd))))
    fun _ => by symm; exact Prod.ext_iff

@[orac_rule]
theorem fst {f : α → β × γ} (hf : Comp o f) : Comp o (fun a => (f a).1) :=
  primrec_comp .fst hf

@[orac_rule]
theorem snd {f : α → β × γ} (hf : Comp o f) : Comp o (fun a => (f a).2) :=
  primrec_comp .snd hf

end Comp

attribute [orac_fallback] Dec.ce

@[orac_rule]
theorem CE.imp {p q : α → Prop} (hp : Dec o p) (hq : CE o q) :
    CE o (fun a => p a → q a) :=
  (hp.nce.or hq).of_eq fun _ => imp_iff_not_or.symm

namespace Dec

variable {p q : α → Prop}

theorem of_eq (hp : Dec o p) (h : ∀ a, p a ↔ q a) : Dec o q :=
  (show p = q by funext a; exact propext (h a)) ▸ hp

theorem of_primrec (hp : PrimrecPred p) : Dec o p :=
  ⟨.of_primrec hp, .of_primrec hp.not⟩

@[orac_rule] theorem const (p : Prop) : Dec o (fun _ : α => p) := of_primrec (.const p)

@[orac_bridge]
theorem comp {f : β → α} (hp : Dec o p) (hf : Comp o f) :
    Dec o (fun b => p (f b)) :=
  ⟨hp.ce.comp hf, hp.nce.comp hf⟩

@[orac_bridge]
theorem comp_ce {f : β → α} (hp : Dec o p) (hf : Comp o f) :
    CE o (fun b => p (f b)) := hp.ce.comp hf

@[orac_bridge]
theorem primrec_comp {f : β → α} (hp : PrimrecPred p) (hf : Comp o f) :
    Dec o (fun b => p (f b)) := (of_primrec hp).comp hf

@[orac_bridge]
theorem primrec_comp_ce {f : β → α} (hp : PrimrecPred p) (hf : Comp o f) :
    CE o (fun b => p (f b)) := (of_primrec hp).comp_ce hf

@[orac_rule] theorem not (hp : Dec o p) : Dec o (fun a => ¬p a) :=
  ⟨hp.nce, hp.ce.of_eq fun _ => not_not.symm⟩

@[orac_rule] theorem and (hp : Dec o p) (hq : Dec o q) : Dec o (fun a => p a ∧ q a) :=
  ⟨hp.ce.and hq.ce, (hp.nce.or hq.nce).of_eq fun _ => not_and_or.symm⟩

@[orac_rule] theorem or (hp : Dec o p) (hq : Dec o q) : Dec o (fun a => p a ∨ q a) :=
  ⟨hp.ce.or hq.ce, (hp.nce.and hq.nce).of_eq fun _ => not_or.symm⟩

@[orac_rule] theorem imp (hp : Dec o p) (hq : Dec o q) : Dec o (fun a => p a → q a) :=
  (hp.not.or hq).of_eq fun _ => imp_iff_not_or.symm

@[orac_rule] theorem iff (hp : Dec o p) (hq : Dec o q) : Dec o (fun a => p a ↔ q a) :=
  ((hp.imp hq).and (hq.imp hp)).of_eq fun _ => iff_iff_implies_and_implies.symm

end Dec

@[orac_rule]
theorem Comp.ite {p : α → Prop} {f g : α → β} [DecidablePred p]
    (hp : Dec o p) (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun a => if p a then f a else g a) := by
  refine CE.of_eq (p := fun x => p x.1 ∧ f x.1 = x.2 ∨ ¬p x.1 ∧ g x.1 = x.2)
    (by orac [hp, hf, hg]) ?_
  intro x; by_cases h : p x.1 <;> simp [h]

@[orac_rule]
theorem Comp.cond {p : α → Bool} {f g : α → β}
    (hp : Comp o p) (hf : Comp o f) (hg : Comp o g) :
    Comp o (fun a => bif p a then f a else g a) :=
  (Comp.ite (p := fun a => p a) (by orac [hp]) hf hg).of_eq fun a => by cases p a <;> rfl

theorem decide_iff {p : α → Prop} [DecidablePred p] :
    Comp o (fun a => decide (p a)) ↔ Dec o p := by
  constructor
  · intro h
    exact Dec.of_eq (p := fun a => decide (p a)) (by orac [h]) (by simp)
  · intro hp
    exact (Comp.ite hp (.const true) (.const false)).of_eq fun _ => by simp

@[orac_rule] theorem Dec.decide {p : α → Prop} [DecidablePred p] (hp : Dec o p) :
    Comp o (fun a => decide (p a)) := decide_iff.mpr hp

/-! ## Finite conjunctions -/

omit [Primcodable β] in
private theorem sync (p : β → ℕ → Prop) (m : ∀ b, Monotone (p b)) (l : List β) :
    (∀ b ∈ l, ∃ n, p b n) ↔ ∃ n, ∀ b ∈ l, p b n := by
  constructor
  · induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.forall_mem_cons]
      rintro ⟨⟨n, hn⟩, h⟩
      obtain ⟨k, hk⟩ := ih h
      exact ⟨max n k, m b (le_max_left ..) hn, fun c hc => m c (le_max_right ..) (hk c hc)⟩
  · exact fun ⟨n, h⟩ b hb => ⟨n, h b hb⟩

section Bounded

variable {p : α → β → Prop} {l : α → List β}

@[orac_rule]
theorem CE.forall_mem (hl : Comp o l) (hp : CE o (Function.uncurry p)) :
    CE o (fun a => ∀ b ∈ l a, p a b) := by
  suffices h : CE o (fun x : α × List β => ∀ b ∈ x.2, p x.1 b) from
    h.comp (Comp.id.pair hl)
  obtain ⟨r, hr, h, m⟩ := hp.normal
  refine ⟨fun x => ∀ b ∈ x.1.2, r ((x.1.1, b), x.2), by primrec [hr], ?_⟩
  rintro ⟨a, l'⟩
  have e b : p a b ↔ ∃ n, r ((a, b), answers o n) := h (a, b)
  simp only [e]
  exact sync _ (fun b => m (a, b)) l'

@[orac_rule]
theorem Dec.forall_mem (hl : Comp o l) (hp : Dec o (Function.uncurry p)) :
    Dec o (fun a => ∀ b ∈ l a, p a b) := by
  refine ⟨CE.forall_mem hl hp.ce, ?_⟩
  simp only [not_forall, exists_prop]
  orac [hl, hp]

@[orac_rule]
theorem Dec.exists_mem (hl : Comp o l) (hp : Dec o (Function.uncurry p)) :
    Dec o (fun a => ∃ b ∈ l a, p a b) := by
  constructor
  · orac [hl, hp]
  · simp only [not_exists, not_and]
    orac [hl, hp]

variable {q : α → ℕ → Prop} {f : α → ℕ}

@[orac_rule]
theorem CE.forall_lt (hf : Comp o f) (hq : CE o (Function.uncurry q)) :
    CE o (fun a => ∀ n < f a, q a n) := by
  simp only [← List.mem_range]
  orac [hf, hq]

@[orac_rule]
theorem CE.forall_le (hf : Comp o f) (hq : CE o (Function.uncurry q)) :
    CE o (fun a => ∀ n ≤ f a, q a n) := by
  simp only [← Nat.lt_succ_iff]
  orac [hf, hq]

@[orac_rule]
theorem Dec.forall_lt (hf : Comp o f) (hq : Dec o (Function.uncurry q)) :
    Dec o (fun a => ∀ n < f a, q a n) := by
  simp only [← List.mem_range]
  orac [hf, hq]

@[orac_rule]
theorem Dec.forall_le (hf : Comp o f) (hq : Dec o (Function.uncurry q)) :
    Dec o (fun a => ∀ n ≤ f a, q a n) := by
  simp only [← Nat.lt_succ_iff]
  orac [hf, hq]

@[orac_rule]
theorem Dec.exists_lt (hf : Comp o f) (hq : Dec o (Function.uncurry q)) :
    Dec o (fun a => ∃ n < f a, q a n) := by
  simp only [← List.mem_range]
  orac [hf, hq]

@[orac_rule]
theorem Dec.exists_le (hf : Comp o f) (hq : Dec o (Function.uncurry q)) :
    Dec o (fun a => ∃ n ≤ f a, q a n) := by
  simp only [← Nat.lt_succ_iff]
  orac [hf, hq]

end Bounded

example {p : α → ℕ → Prop} {f : α → List ℕ}
    (hp : CE o (Function.uncurry p)) (hf : Comp o f) :
    CE o (fun a => ∃ m, ∀ n ∈ f a, p a (m + n) ∨ n < 42) := by
  orac [hp, hf]

/-! ## Primitive recursion -/

omit [Primcodable β] in
private theorem runs_iff
    (R : ℕ → β → Prop) (step : ℕ → β → β → Prop)
    (h : ∀ n y, R (n+1) y ↔ ∃ x, R n x ∧ step n x y)
    (d : β) (n : ℕ) (y : β) :
    R n y ↔
      ∃ l : List β, R 0 (l.getD n d) ∧
        (∀ i < n, step i (l.getD (n-i) d) (l.getD (n-(i+1)) d)) ∧
        l.getD 0 d = y := by
  have cons (x : β) l i : (x :: l).getD (i+1) d = l.getD i d := by simp
  have tail (l : List β) i : l.tail.getD i d = l.getD (i+1) d := by cases l <;> simp
  induction n generalizing y with
  | zero =>
    constructor
    · intro hy
      exact ⟨[y], by simpa⟩
    · rintro ⟨_, h₀, _, rfl⟩
      exact h₀
  | succ n ih =>
    rw [h]
    constructor
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨l, h₀, hs, rfl⟩ := (ih x).mp hx
      refine ⟨y :: l, by rw [cons]; exact h₀, ?_, by simp⟩
      intro i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
      · rw [Nat.succ_sub (by omega : i ≤ n), Nat.succ_sub hi', cons, cons]
        exact hs i hi'
      · simpa using hxy
    · rintro ⟨l, h₀, hs, rfl⟩
      refine ⟨l.getD 1 d, (ih _).mpr ⟨l.tail, by rw [tail]; exact h₀, ?_, tail l 0⟩, ?_⟩
      · intro i hi
        have k := hs i (by omega)
        rw [Nat.succ_sub (by omega : i ≤ n), Nat.succ_sub hi] at k
        rw [tail, tail]; exact k
      · simpa using hs n (by omega)

/-- Nondeterministic iteration for a specified number of steps. -/
theorem CE.iteration {init : α → β → Prop} {step : α → ℕ → β → β → Prop}
    {R : α → ℕ → β → Prop} (hi : CE o (Function.uncurry init))
    (hs : CE o (fun t : α × ℕ × β × β => step t.1 t.2.1 t.2.2.1 t.2.2.2))
    (h₀ : ∀ a x, R a 0 x ↔ init a x)
    (h₁ : ∀ a n y, R a (n+1) y ↔ ∃ x, R a n x ∧ step a n x y) :
    CE o (fun t : α × ℕ × β => R t.1 t.2.1 t.2.2) := by
  have e a n y := runs_iff (R a) (step a) (h₁ a) y n y
  -- rewrite one layer
  refine CE.of_eq ?_ (fun t => (e t.1 t.2.1 t.2.2).symm)
  simp only [h₀]
  orac [hi, hs]

/-- Primitive recursion. -/
theorem Comp.rec {F : α → ℕ → β} {g : α → ℕ → β → β}
    (h₀ : Comp o (fun a => F a 0))
    (hg : Comp o (fun t : α × ℕ × β => g t.1 t.2.1 t.2.2))
    (h : ∀ a n, F a (n+1) = g a n (F a n)) :
    Comp o (Function.uncurry F) := by
  have hr := CE.iteration (init := fun a x => F a 0 = x)
    (step := fun a n x y => g a n x = y) (R := fun a n x => F a n = x)
    h₀.graph (by orac [hg]) (by simp) (by simp [h])
  exact hr.comp_primrec (f := fun t : (α × ℕ) × β => (t.1.1, t.1.2, t.2)) (by primrec)

@[orac_rule]
theorem Comp.nat_rec {n : α → ℕ} {f : α → β} {g : α → ℕ → β → β}
    (hn : Comp o n) (hf : Comp o f)
    (hg : Comp o (fun t : α × ℕ × β => g t.1 t.2.1 t.2.2)) :
    Comp o (fun a => Nat.rec (motive := fun _ => β) (f a) (g a) (n a)) :=
  (Comp.rec (F := fun a => Nat.rec (motive := fun _ => β) (f a) (g a))
    (g := g) hf hg (by intros; rfl)).comp (Comp.id.pair hn)

theorem Comp.rec₁ {F : ℕ → β} {g : ℕ → β → β}
    (hg : Comp o (Function.uncurry g)) (h : ∀ n, F (n+1) = g n (F n)) : Comp o F :=
  (Comp.rec (F := fun _ : Unit => F) (g := fun _ => g)
    (.const _) (hg.comp (by orac)) (fun _ => h)).comp ((Comp.const ()).pair Comp.id)

/-! ## Lists -/

namespace Comp

theorem list_getD : Comp o (fun t : List α × ℕ × α => t.1.getD t.2.1 t.2.2) := by
  orac

@[orac_rule]
theorem option_elim {f : α → Option β} {n : α → γ} {g : α → β → γ}
    (hf : Comp o f) (hn : Comp o n) (hg : Comp o (Function.uncurry g)) :
    Comp o (fun a => (f a).elim (n a) (g a)) := by
  refine CE.of_eq (p := fun t =>
    f t.1 = none ∧ n t.1 = t.2 ∨ ∃ b, f t.1 = some b ∧ g t.1 b = t.2)
    (by orac [hf, hn, hg]) ?_
  rintro ⟨a, c⟩; dsimp; cases f a <;> simp

@[orac_rule]
theorem option_bind {f : α → Option β} {g : α → β → Option γ}
    (hf : Comp o f) (hg : Comp o (Function.uncurry g)) :
    Comp o (fun a => (f a).bind (g a)) :=
  (option_elim hf (.const none) hg).of_eq fun a => by cases f a <;> rfl

@[orac_rule]
theorem option_map {f : α → Option β} {g : α → β → γ}
    (hf : Comp o f) (hg : Comp o (Function.uncurry g)) :
    Comp o (fun a => (f a).map (g a)) :=
  (option_bind hf (g := fun a b => some (g a b)) (by orac [hg])).of_eq fun a => by
    cases f a <;> rfl

@[orac_rule]
theorem list_foldl {l : α → List β} {f : α → γ} {g : α → γ → β → γ}
    (hl : Comp o l) (hf : Comp o f)
    (hg : Comp o (fun t : α × γ × β => g t.1 t.2.1 t.2.2)) :
    Comp o (fun a => (l a).foldl (g a) (f a)) := by
  let F a n := ((l a).take n).foldl (g a) (f a)
  have hF : Comp o (Function.uncurry F) := by
    refine Comp.rec (g := fun a n x => (l a)[n]?.elim x (g a x))
      (by simpa [F]) (by orac [hl, hg]) ?_
    intro a n
    simp only [F, List.take_add_one, List.foldl_append]
    cases (l a)[n]? <;> simp
  simpa [Function.uncurry, F] using
    hF.comp (g := fun a => (a, (l a).length)) (by orac [hl])

@[orac_rule]
theorem list_foldr {l : α → List β} {f : α → γ} {g : α → β → γ → γ}
    (hl : Comp o l) (hf : Comp o f)
    (hg : Comp o (fun t : α × β × γ => g t.1 t.2.1 t.2.2)) :
    Comp o (fun a => (l a).foldr (g a) (f a)) := by
  refine Comp.of_eq (f := fun a => (l a).reverse.foldl (fun x b => g a b x) (f a))
    (by orac [hl, hf, hg]) ?_
  simp

@[orac_rule]
theorem list_filterMap {l : α → List β} {f : α → β → Option γ}
    (hl : Comp o l) (hf : Comp o (Function.uncurry f)) :
    Comp o (fun a => (l a).filterMap (f a)) := by
  refine Comp.of_eq (f := fun a => (l a).foldr (fun b x => (f a b).elim x (· :: x)) [])
    (by orac [hl, hf]) ?_
  intro a; induction l a with
  | nil => rfl
  | cons b l ih => rw [List.filterMap_cons, List.foldr_cons, ih]; cases f a b <;> rfl

@[orac_rule]
theorem list_map {l : α → List β} {f : α → β → γ}
    (hl : Comp o l) (hf : Comp o (Function.uncurry f)) :
    Comp o (fun a => (l a).map (f a)) := by
  refine Comp.of_eq (f := fun a => (l a).filterMap (some ∘ f a))
    (by orac [hl, hf]) ?_
  simp

@[orac_rule]
theorem list_filter {l : α → List β} {f : α → β → Bool}
    (hl : Comp o l) (hf : Comp o (Function.uncurry f)) :
    Comp o (fun a => (l a).filter (f a)) := by
  simp only [← List.filterMap_eq_filter, Option.guard]
  orac [hl, hf]

@[orac_rule]
theorem list_flatMap {l : α → List β} {f : α → β → List γ}
    (hl : Comp o l) (hf : Comp o (Function.uncurry f)) :
    Comp o (fun a => (l a).flatMap (f a)) := by
  simp only [List.flatMap_def]
  orac [hl, hf]

@[orac_rule]
theorem list_sum [AddMonoid β] {l : α → List β}
    (hl : Comp o l) (ha : Comp o (fun t : β × β => t.1 + t.2)) :
    Comp o (fun a => (l a).sum) := by
  change Comp o (fun a => (l a).foldr (· + ·) 0)
  orac [hl, ha]

end Comp

/-! ## Oracle access and reducibility -/

theorem Comp.refl (o : Oracle) : Comp o o := by
  refine ⟨fun t => t.2[t.1.1]? = some t.1.2, by primrec, ?_⟩
  rintro ⟨n, y⟩
  simp only [answers, List.getElem?_eq_some_iff, List.length_map, List.length_range,
    List.getElem_map, List.getElem_range]
  exact ⟨fun h => ⟨n+1, by omega, h⟩, fun ⟨_, _, h⟩ => h⟩

@[orac_atom] theorem Comp.zero : Comp o (0 : Oracle) := .const 0

theorem Comp.answers (h : Comp o o') : Comp o (answers o') := by
  unfold Randomness.answers
  orac [h]

@[orac_atom] theorem answers_comp (o : Oracle) : Comp o (answers o) :=
  (Comp.refl o).answers

theorem CE.mono {p : α → Prop} (hp : CE o p) (h : Comp o' o) : CE o' p := by
  obtain ⟨r, hr, e⟩ := hp
  exact CE.of_eq (by orac [hr, h.answers]) fun a => (e a).symm

theorem Dec.mono {p : α → Prop} (hp : Dec o p) (h : Comp o' o) : Dec o' p :=
  ⟨hp.ce.mono h, hp.nce.mono h⟩

theorem Comp.mono {f : α → β} (hf : Comp o f) (h : Comp o' o) : Comp o' f :=
  hf.graph.mono h

theorem join_left (o o' : Oracle) : Comp (join o o') o :=
  ((Comp.refl _).comp (g := Nat.pair 0) (by orac)).of_eq fun _ => by simp [join]

theorem join_right (o o' : Oracle) : Comp (join o o') o' :=
  ((Comp.refl _).comp (g := Nat.pair 1) (by orac)).of_eq fun _ => by simp [join]

theorem Comp.join {p q : Oracle} (hp : Comp o p) (hq : Comp o q) : Comp o (join p q) := by
  unfold Randomness.join; orac [hp, hq]

theorem join_iff {p q : Oracle} : Comp o (join p q) ↔ Comp o p ∧ Comp o q :=
  ⟨fun h => ⟨(join_left p q).mono h, (join_right p q).mono h⟩, fun h => h.1.join h.2⟩

/-! ## Enumeration and search -/

theorem CE.enum_iff {p : α → Prop} :
    CE o p ↔ ∃ f : ℕ → Option α, Comp o f ∧ ∀ a, p a ↔ ∃ n, f n = some a := by
  constructor
  · classical
    rintro ⟨r, hr, h⟩
    let f := fun n : ℕ => (decode n.unpair.1).bind fun a =>
      if r (a, answers o n.unpair.2) then some a else none
    refine ⟨f, by unfold f; orac [hr], fun a => ?_⟩
    rw [h]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨Nat.pair (encode a) n, by simp [f, hn]⟩
    · rintro ⟨n, e⟩
      simp [f, Option.bind_eq_some_iff] at e
      exact ⟨_, e.2⟩
  · rintro ⟨f, hf, h⟩
    exact CE.of_eq (by orac [hf]) fun a => (h a).symm

theorem Dec.find {p : α → ℕ → Prop} [DecidableRel p]
    (hp : Dec o (Function.uncurry p)) (h : ∀ a, ∃ n, p a n) :
    Comp o (fun a => Nat.find (h a)) := by
  unfold Comp
  simp only [Nat.find_eq_iff]
  orac [hp]

/-- Effective choice for a total c.e. relation. -/
theorem CE.choose {p : α → β → Prop} (hp : CE o (Function.uncurry p))
    (h : ∀ a, ∃ b, p a b) :
    ∃ f, Comp o f ∧ ∀ a, p a (f a) := by
  classical
  cases isEmpty_or_nonempty α
  · exact ⟨isEmptyElim, (CE.const True).of_eq fun x => isEmptyElim x.1, fun a => isEmptyElim a⟩
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨d, _⟩ := h a₀
  obtain ⟨r, hr, e⟩ := hp
  let g := fun n : ℕ => (decode n.unpair.1).getD d
  let q a n := r ((a, g n), answers o n.unpair.2)
  have hq : Dec o (Function.uncurry q) := by unfold q g; orac [hr]
  have ex (a) : ∃ n, q a n := by
    obtain ⟨b, hb⟩ := h a
    obtain ⟨k, hk⟩ := (e (a, b)).mp hb
    exact ⟨Nat.pair (encode b) k, by simpa [q, g]⟩
  exact ⟨_, Comp.primrec_comp (f := g) (by unfold g; primrec) (hq.find ex),
    fun a => (e (a, _)).mpr ⟨_, Nat.find_spec (ex a)⟩⟩

/-! ## The jump -/

open Nat.Partrec.Code

@[orac_atom]
theorem ce_W (o : Oracle) : CE o (fun t : ℕ × α => W o t.1 t.2) := by
  simp only [Randomness.W, evaln_complete, Option.mem_def]
  orac [primrec_evaln]

theorem CE.index {p : α → Prop} (hp : CE o p) : ∃ i, ∀ a, W o i a ↔ p a := by
  classical
  obtain ⟨r, hr, h⟩ := hp
  have hf : Computable (fun x => if r x then (0 : ℕ) else 1) :=
    (Primrec.ite hr (.const 0) (.const 1)).to_comp
  obtain ⟨c, hc⟩ := exists_code.mp hf
  refine ⟨encode c, fun a => ?_⟩
  rw [Randomness.W, Denumerable.ofNat_encode, hc, h]
  simp

theorem W_encode (o : Oracle) (i : ℕ) (a : α) : W o i (encode a) ↔ W o i a :=
  Iff.rfl

theorem CE.jump {p : α → Prop} (hp : CE o p) : Dec (jump o) p := by
  obtain ⟨i, hi⟩ := hp.index
  exact Dec.of_eq (p := fun a => Randomness.jump o (Nat.pair i (encode a)) = 1)
    (by orac [Comp.refl (Randomness.jump o)]) fun a => by simp [Randomness.jump, W_encode, hi]

open Classical in
theorem jump_comp (h : ∀ p : ℕ → Prop, CE o p → Dec o' p) : Comp o' (jump o) :=
  Comp.ite (h _ (by orac)) (.const _) (.const _)

theorem comp_jump (o : Oracle) : Comp (jump o) o :=
  (Comp.refl o).graph.jump.ce

theorem jump_mono (h : Comp o' o) : Comp (jump o') (jump o) :=
  jump_comp fun _ hp => (hp.mono h).jump

theorem jump_strict (o : Oracle) : ¬Comp o (jump o) := by
  intro h
  have d : CE o (fun i => W o i i) := by orac
  obtain ⟨i, hi⟩ := (d.jump.mono h).nce.index
  exact iff_not_self (hi i)

/-! ## Comparison with mathlib -/

private theorem ce_some {f : α → β} :
    CE o (fun t : α × β => t.2 ∈ Part.some (f t.1)) ↔ Comp o f := by
  simp only [Part.mem_some_iff]
  simp only [Comp]
  exact ⟨fun h => h.of_eq fun _ => eq_comm, fun h => h.of_eq fun _ => eq_comm⟩

private theorem rec_ce {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {(o : ℕ →. ℕ)} f) :
    CE o (fun t : ℕ × ℕ => t.2 ∈ f t.1) := by
  induction hf with
  | zero => exact ce_some.mpr (.const 0)
  | succ => exact ce_some.mpr (.of_primrec .succ)
  | left => exact ce_some.mpr ((Comp.of_primrec .unpair).fst)
  | right => exact ce_some.mpr ((Comp.of_primrec .unpair).snd)
  | oracle g hg =>
    rw [Set.mem_singleton_iff.mp hg]
    exact ce_some.mpr (.refl o)
  | comp _ _ ih jh =>
    unfold PFun at *
    simp only [Part.bind_eq_bind, Part.mem_bind_iff]
    orac [id ih, id jh]
  | pair _ _ ih jh =>
    simp only [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff]
    orac [id ih, id jh]
  | rfind _ ih =>
    unfold PFun at *
    conv => enter [2, t]; dsimp only; erw [Nat.mem_rfind]
    simp only [Part.map_eq_map, Part.mem_map_iff, decide_eq_true_eq,
      exists_eq_right, decide_eq_false_iff_not]
    orac [id ih]
  | @prec f g _ _ ih jh =>
    let F (a : ℕ) := Nat.rec (motive := fun _ => Part ℕ) (f a)
      (fun n z => z.bind fun x => g (Nat.pair a (Nat.pair n x)))
    have h := CE.iteration (init := fun a x => x ∈ f a) (R := fun a n x => x ∈ F a n)
      (step := fun a n x y => y ∈ g (Nat.pair a (Nat.pair n x)))
      ih (by orac [id jh]) (fun _ _ => Iff.rfl) (fun _ _ _ => Part.mem_bind_iff)
    exact h.comp (f := fun t : ℕ × ℕ => (t.1.unpair.1, t.1.unpair.2, t.2)) (by orac)

-- For the converse we only need to program one search on ℕ.

private def Total (o f : ℕ → ℕ) : Prop :=
  Nat.RecursiveIn {(o : ℕ →. ℕ)} (fun n => Part.some (f n))

namespace Total

variable {f g : ℕ → ℕ}

private theorem of_pr (hf : Primrec f) : Total o f :=
  (Primrec.nat_iff.mp hf).recursiveIn

private theorem of_eq (hf : Total o f) (e : ∀ n, f n = g n) : Total o g :=
  (show f = g from funext e) ▸ hf

private theorem comp (hf : Total o f) (hg : Total o g) : Total o (fun n => f (g n)) :=
  (Nat.RecursiveIn.comp hf hg).of_eq fun _ => by simp

private theorem post {p : ℕ → ℕ → ℕ} (hf : Total o f) (hp : Primrec₂ p) :
    Total o (fun n => p n (f n)) := by
  have h : Total o (fun n => Nat.pair n (f n)) :=
    (Nat.RecursiveIn.pair (of_pr Primrec.id) hf).of_eq fun _ => by simp [Seq.seq]
  have k : Primrec (fun n : ℕ => p n.unpair.1 n.unpair.2) := by primrec [hp]
  exact ((of_pr k).comp h).of_eq fun _ => by simp

private theorem prec (hg : Total o g)
    (step : ∀ n, f (n+1) = g (Nat.pair 0 (Nat.pair n (f n)))) :
    Total o f := by
  refine ((Nat.RecursiveIn.prec (of_pr (.const (f 0))) hg).comp
    (of_pr (f := Nat.pair 0) (by primrec))).of_eq fun n => ?_
  simp
  induction n with
  | zero => rfl
  | succ n ih => rw [step]; simp [ih]

private theorem prefix_code : Total o (fun n => encode (answers o n)) := by
  have ho : Total o o := Nat.RecursiveIn.oracle _ (Set.mem_singleton _)
  let read := fun n : ℕ => n.unpair.2.unpair.1
  let update := fun (n x : ℕ) => encode ((decode n.unpair.2.unpair.2).getD [] ++ [x])
  have k := (ho.comp (of_pr (f := read) (by unfold read; primrec))).post (p := update)
    (by unfold update; primrec)
  exact k.prec fun n => by simp [update, read, answers, List.range_succ]

end Total

private theorem search {f : ℕ →. ℕ} {p : ℕ → ℕ}
    (hp : Total o p)
    (spec : ∀ a x, x ∈ f a ↔ ∃ k, p (Nat.pair a (Nat.pair x k)) = 0) :
    Nat.RecursiveIn {(o : ℕ →. ℕ)} f := by
  let test (a n : ℕ) := decide (p (Nat.pair a n) = 0)
  let F (a : ℕ) := Nat.rfind (fun n => Part.some (test a n))
  have hf : Nat.RecursiveIn {(o : ℕ →. ℕ)} F :=
    (Nat.RecursiveIn.rfind hp).of_eq fun _ => by simp [F, test]
  refine (Nat.RecursiveIn.left.comp hf).of_eq fun a => Part.ext fun x => ?_
  have ok (n : ℕ) (hn : n ∈ F a) : n.unpair.1 ∈ f a := by
    have ht : test a n = true := (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
    exact (spec a _).mpr ⟨n.unpair.2, by simpa [test] using ht⟩
  simp only [Part.bind_eq_bind, Part.mem_bind_iff, Part.coe_some, Part.mem_some_iff]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ok n hn
  · intro hx
    obtain ⟨k, hk⟩ := (spec a x).mp hx
    obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := test a) (m := Nat.pair x k) (by simp [test, hk])
    exact ⟨n, hn, Part.mem_unique hx (ok n hn)⟩

theorem nat_recursiveIn_iff {f : ℕ →. ℕ} :
    Nat.RecursiveIn {(o : ℕ →. ℕ)} f ↔ CE o (fun t : ℕ × ℕ => t.2 ∈ f t.1) := by
  refine ⟨rec_ce, ?_⟩
  classical
  rintro ⟨r, hr, h⟩
  let len := fun n : ℕ => n.unpair.2.unpair.2
  let check := fun (n l : ℕ) =>
    if r ((n.unpair.1, n.unpair.2.unpair.1), (decode l).getD []) then 0 else 1
  have k := ((Total.prefix_code (o := o)).comp (Total.of_pr (f := len) (by unfold len; primrec))).post
    (p := check) (by unfold check; primrec [hr])
  refine search k fun a x => ?_
  simpa [check, len] using h (a, x)

/-- Relative partial recursiveness iff graph relatively c.e. -/
theorem recursiveIn_iff {f : α →. β} :
    RecursiveIn {(o : ℕ →. ℕ)} f ↔ CE o (fun t : α × β => t.2 ∈ f t.1) := by
  erw [RecursiveIn, nat_recursiveIn_iff]
  constructor
  · intro h
    refine (h.comp_primrec (f := fun t : α × β => (encode t.1, encode t.2))
      (by primrec)).of_eq ?_
    simp
  · intro h
    simp only [Part.mem_bind_iff, Part.mem_coe, Option.mem_def, Part.mem_map_iff]
    orac [id h]

/-- Relative computability of total functions: agreement with mathlib. -/
theorem computableIn_iff {f : α → β} :
    ComputableIn {(o : ℕ →. ℕ)} f ↔ Comp o f := by
  erw [ComputableIn, recursiveIn_iff, ce_some]

theorem equivOracle_iff :
    EquivOracle o o' ↔ TuringEquivalent o o' :=
  (and_congr computableIn_iff.symm computableIn_iff.symm).trans and_comm

theorem partrec_iff {f : α →. β} :
    Partrec f ↔ CE 0 (fun t : α × β => t.2 ∈ f t.1) := by
  rw [← recursiveIn_iff]
  exact ⟨Partrec.recursiveIn, RecursiveIn.partrec_of_const (s := Part.some 0)⟩

theorem computable_iff {f : α → β} : Computable f ↔ Comp 0 f := by
  rw [Computable, partrec_iff]
  exact ce_some (f := f)

theorem repred_iff {p : α → Prop} : REPred p ↔ CE 0 p := by
  erw [REPred, partrec_iff]
  simp only [Part.mem_assert_iff, Part.mem_some_iff, exists_prop, and_true]
  exact ⟨fun h => h.comp_primrec (Primrec.id.pair (.const ())), fun h => h.comp_primrec .fst⟩

theorem computablePred_iff {p : α → Prop} : ComputablePred p ↔ Dec 0 p := by
  classical
  rw [computablePred_iff_computable_decide, computable_iff, decide_iff]

theorem Comp.of_computable {f : α → β} (hf : Computable f) : Comp o f :=
  (computable_iff.mp hf).mono .zero

theorem CE.of_repred {p : α → Prop} (hp : REPred p) : CE o p :=
  (repred_iff.mp hp).mono .zero

end

/-! ## (Semi)computable reals -/

open Filter Encodable
open scoped Topology

variable {o o' : Oracle}
variable {α β : Type} [Primcodable α] [Primcodable β] {x : ℝ}
variable {f g : α → ℝ} {r : β → α}

theorem Leo.ce (hf : Leo o f) :
    CE o (fun t : α × ℚ => (t.2 : ℝ) < f t.1) := hf

theorem Leo.mono (hf : Leo o f) (h : Comp o' o) : Leo o' f :=
  hf.ce.mono h

theorem Leo.of_eq (hf : Leo o f) (e : ∀ a, f a = g a) : Leo o g :=
  (show f = g from funext e) ▸ hf

@[orac_bridge]
theorem Leo.comp (hf : Leo o f) (hr : Comp o r) :
    Leo o (fun b => f (r b)) :=
  hf.ce.comp (f := fun t : β × ℚ => (r t.1, t.2)) (by orac [hr])

@[orac_bridge]
theorem RealComp.comp_leo (hf : RealComp o f) (hr : Comp o r) :
    Leo o (fun b => f (r b)) := hf.leo.comp hr

theorem Upper.ce (hf : Upper o f) :
    CE o (fun t : α × ℚ => f t.1 < t.2) := hf

theorem Upper.mono (hf : Upper o f) (h : Comp o' o) : Upper o' f :=
  hf.ce.mono h

theorem Upper.of_eq (hf : Upper o f) (e : ∀ a, f a = g a) : Upper o g :=
  (show f = g from funext e) ▸ hf

@[orac_bridge]
theorem Upper.comp (hf : Upper o f) (hr : Comp o r) :
    Upper o (fun b => f (r b)) :=
  hf.ce.comp (f := fun t : β × ℚ => (r t.1, t.2)) (by orac [hr])

@[orac_bridge]
theorem RealComp.comp_upper (hf : RealComp o f) (hr : Comp o r) :
    Upper o (fun b => f (r b)) := hf.upper.comp hr

theorem RealComp.mono (hf : RealComp o f) (h : Comp o' o) : RealComp o' f :=
  ⟨hf.leo.mono h, hf.upper.mono h⟩

theorem RealComp.of_eq (hf : RealComp o f) (e : ∀ a, f a = g a) : RealComp o g :=
  (show f = g from funext e) ▸ hf

@[orac_bridge]
theorem RealComp.comp (hf : RealComp o f) (hr : Comp o r) :
    RealComp o (fun b => f (r b)) :=
  ⟨hf.leo.comp hr, hf.upper.comp hr⟩

attribute [orac_fallback] RealComp.leo RealComp.upper

@[orac_rule]
theorem RealComp.ratCast {q : α → ℚ} (hq : Comp o q) :
    RealComp o (fun a => (q a : ℝ)) := by
  constructor
  · simp only [Leo, Rat.cast_lt]; orac [hq]
  · simp only [Upper, Rat.cast_lt]; orac [hq]

@[orac_rule]
theorem RealComp.natCast {n : α → ℕ} (hn : Comp o n) :
    RealComp o (fun a => (n a : ℝ)) := by
  simpa using RealComp.ratCast (o := o) (q := fun a => (n a : ℚ)) (by orac [hn])

@[orac_rule]
theorem RealComp.intCast {n : α → ℤ} (hn : Comp o n) :
    RealComp o (fun a => (n a : ℝ)) := by
  simpa using RealComp.ratCast (o := o) (q := fun a => (n a : ℚ)) (by orac [hn])

@[orac_rule] theorem RealComp.zero : RealComp o (fun _ : α => 0) := by
  simpa using RealComp.natCast (Comp.const (α := α) (o := o) 0)

@[orac_rule] theorem RealComp.one : RealComp o (fun _ : α => 1) := by
  simpa using RealComp.natCast (Comp.const (α := α) (o := o) 1)

@[orac_rule] theorem RealComp.numeral (n : ℕ) [n.AtLeastTwo] :
    RealComp o (fun _ : α => ofNat(n)) :=
  RealComp.natCast (.const n)

@[orac_rule]
theorem CE.lt (hf : Upper o f) (hg : Leo o g) : CE o (fun a => f a < g a) :=
  (CE.ex (r := fun a q => f a < (q : ℚ) ∧ (q : ℝ) < g a) (hf.ce.and hg.ce)).of_eq fun _ =>
    ⟨fun ⟨_, h, k⟩ => lt_trans h k, exists_rat_btwn⟩

theorem RealComp.lt (hf : RealComp o f) (hg : RealComp o g) : CE o (fun a => f a < g a) :=
  CE.lt hf.upper hg.leo

@[orac_rule] theorem Leo.neg (hf : Leo o f) : Upper o (fun a => -f a) := by
  exact (hf.ce.comp_primrec (f := fun t : α × ℚ => (t.1, -t.2)) (by primrec)).of_eq
    fun t => by simpa only [Rat.cast_neg] using
      (neg_lt (a := f t.1) (b := (t.2 : ℝ))).symm

@[orac_rule] theorem Upper.neg (hf : Upper o f) : Leo o (fun a => -f a) := by
  exact (hf.ce.comp_primrec (f := fun t : α × ℚ => (t.1, -t.2)) (by primrec)).of_eq
    fun t => by simpa only [Rat.cast_neg] using
      (lt_neg (a := (t.2 : ℝ)) (b := f t.1)).symm

@[orac_rule] theorem RealComp.neg (hf : RealComp o f) : RealComp o (fun a => -f a) :=
  ⟨hf.upper.neg, hf.leo.neg⟩

section

variable {φ : α → ℝ → ℝ}

theorem Leo.map (hf : Leo o f) (hr : Leo o (fun t : α × ℚ => φ t.1 t.2))
    (hm : ∀ a, Monotone (φ a)) (hc : ∀ a, Continuous (φ a)) :
    Leo o (fun a => φ a (f a)) := by
  refine CE.of_eq (p := fun t => ∃ q : ℚ, (q : ℝ) < f t.1 ∧ (t.2 : ℝ) < φ t.1 q)
    (by orac [hf, hr]) ?_
  rintro ⟨a, y⟩
  constructor
  · exact fun ⟨_, hq, k⟩ => k.trans_le (hm a hq.le)
  · intro h
    obtain ⟨l, hl, k⟩ := exists_Ioc_subset_of_mem_nhds
      ((hc a).continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)) (exists_lt (f a))
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hl
    exact ⟨q, hq', k ⟨hq, hq'.le⟩⟩

theorem Upper.map (hf : Upper o f) (hr : Upper o (fun t : α × ℚ => φ t.1 t.2))
    (hm : ∀ a, Monotone (φ a)) (hc : ∀ a, Continuous (φ a)) :
    Upper o (fun a => φ a (f a)) := by
  refine CE.of_eq (p := fun t => ∃ q : ℚ, f t.1 < q ∧ φ t.1 q < t.2)
    (by orac [hf, hr]) ?_
  rintro ⟨a, y⟩
  constructor
  · exact fun ⟨_, hq, k⟩ => (hm a hq.le).trans_lt k
  · intro h
    obtain ⟨u, hu, k⟩ := exists_Ico_subset_of_mem_nhds
      ((hc a).continuousAt.preimage_mem_nhds (Iio_mem_nhds h)) (exists_gt (f a))
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hu
    exact ⟨q, hq, k ⟨hq.le, hq'⟩⟩

theorem RealComp.map (hf : RealComp o f) (hr : RealComp o (fun t : α × ℚ => φ t.1 t.2))
    (hm : ∀ a, Monotone (φ a)) (hc : ∀ a, Continuous (φ a)) :
    RealComp o (fun a => φ a (f a)) :=
  ⟨hf.leo.map hr.leo hm hc, hf.upper.map hr.upper hm hc⟩

end

@[orac_rule]
theorem Leo.add (hf : Leo o f) (hg : Leo o g) :
    Leo o (fun a => f a + g a) := by
  refine hf.map (φ := fun a x => x + g a) ?_
    (fun _ _ _ h => add_le_add h le_rfl) (fun _ => continuous_id.add continuous_const)
  refine (hg.comp (r := Prod.fst) (by orac)).map (φ := fun (t : α × ℚ) y => (t.2 : ℝ) + y) ?_
    (fun _ _ _ h => add_le_add le_rfl h) (fun _ => continuous_const.add continuous_id)
  simp only [← Rat.cast_add]
  orac

@[orac_rule]
theorem Upper.add (hf : Upper o f) (hg : Upper o g) :
    Upper o (fun a => f a + g a) := by
  simpa only [← neg_add, neg_neg] using (hf.neg.add hg.neg).neg

@[orac_rule]
theorem RealComp.add (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => f a + g a) :=
  ⟨hf.leo.add hg.leo, hf.upper.add hg.upper⟩

@[orac_rule] theorem Leo.sub (hf : Leo o f) (hg : Upper o g) :
    Leo o (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[orac_rule] theorem Leo.max (hf : Leo o f) (hg : Leo o g) :
    Leo o (fun a => max (f a) (g a)) := by
  simp only [Leo, lt_max_iff]
  orac [hf, hg]

@[orac_rule] theorem Leo.min (hf : Leo o f) (hg : Leo o g) :
    Leo o (fun a => min (f a) (g a)) := by
  simp only [Leo, lt_min_iff]
  orac [hf, hg]

@[orac_rule] theorem Upper.sub (hf : Upper o f) (hg : Leo o g) :
    Upper o (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[orac_rule] theorem Upper.max (hf : Upper o f) (hg : Upper o g) :
    Upper o (fun a => max (f a) (g a)) := by
  simp only [Upper, max_lt_iff]
  orac [hf, hg]

@[orac_rule] theorem Upper.min (hf : Upper o f) (hg : Upper o g) :
    Upper o (fun a => min (f a) (g a)) := by
  simp only [Upper, min_lt_iff]
  orac [hf, hg]

@[orac_rule] theorem RealComp.sub (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => f a - g a) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

@[orac_rule] theorem RealComp.max (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => max (f a) (g a)) :=
  ⟨hf.leo.max hg.leo, hf.upper.max hg.upper⟩

@[orac_rule] theorem RealComp.min (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => min (f a) (g a)) :=
  ⟨hf.leo.min hg.leo, hf.upper.min hg.upper⟩

@[orac_rule] theorem RealComp.abs (hf : RealComp o f) : RealComp o (fun a => |f a|) := by
  simp only [abs_eq_max_neg]
  orac [hf]

private theorem pos_mul (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => max (f a) 0 * max (g a) 0) := by
  refine hf.map (φ := fun a x => max x 0 * max (g a) 0) ?_
    (fun _ _ _ h => mul_le_mul_of_nonneg_right (max_le_max h le_rfl) (le_max_right ..))
    (fun _ => (continuous_id.max continuous_const).mul continuous_const)
  refine (hg.comp (r := Prod.fst) (by orac)).map
    (φ := fun (t : α × ℚ) y => max (t.2 : ℝ) 0 * max y 0) ?_
    (fun _ _ _ h => mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (le_max_right ..))
    (fun _ => continuous_const.mul (continuous_id.max continuous_const))
  have e (x y : ℚ) :
      max (x : ℝ) 0 * max (y : ℝ) 0 = (↑(max x 0 * max y 0) : ℝ) := by norm_cast
  simp only [e]
  orac

@[orac_rule]
theorem RealComp.mul (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => f a * g a) := by
  refine (((pos_mul hf hg).sub (pos_mul hf hg.neg)).sub
    ((pos_mul hf.neg hg).sub (pos_mul hf.neg hg.neg))).of_eq ?_
  intro a
  simp only [← mul_sub, ← sub_mul]
  exact congrArg₂ (· * ·) (posPart_sub_negPart (f a)) (posPart_sub_negPart (g a))

private theorem pos_pow {n : α → ℕ} (hf : RealComp o f) (hn : Comp o n) :
    RealComp o (fun a => max (f a) 0 ^ n a) := by
  refine hf.map (φ := fun a x => max x 0 ^ n a) ?_
    (fun _ _ _ h => pow_le_pow_left₀ (le_max_right ..) (max_le_max h le_rfl) _)
    (fun _ => (continuous_id.max continuous_const).pow _)
  have e (x : ℚ) (k : ℕ) : max (x : ℝ) 0 ^ k = (↑(max x 0 ^ k) : ℝ) := by norm_cast
  simp only [e]
  orac [hn]

@[orac_rule]
theorem RealComp.pow {n : α → ℕ} (hf : RealComp o f) (hn : Comp o n) :
    RealComp o (fun a => f a ^ n a) := by
  have rat (z : ℚ) : RealComp o (fun a => (z : ℝ) ^ n a) := by
    simp only [← Rat.cast_pow]
    orac [hn]
  refine ((pos_pow hf hn).add ((rat (-1)).mul ((pos_pow hf.neg hn).sub (rat 0)))).of_eq ?_
  intro a
  simp only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, mul_sub, ← mul_pow, neg_one_mul, neg_zero]
  rcases le_total (f a) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), neg_neg, add_sub_cancel]
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), neg_zero, sub_self, add_zero]

theorem RealComp.div (hf : RealComp o f) (hg : RealComp o g) (h : ∀ a, g a ≠ 0) :
    RealComp o (fun a => f a / g a) := by
  have e a : f a / g a = f a * g a / (g a)^2 := by
    rw [sq, mul_div_mul_right _ _ (h a)]
  have hp a := sq_pos_of_ne_zero (h a)
  constructor
  · simp only [Leo, e, lt_div_iff₀ (hp _)]
    orac [hf, hg]
  · simp only [Upper, e, div_lt_iff₀ (hp _)]
    orac [hf, hg]

theorem RealComp.inv (hf : RealComp o f) (h : ∀ a, f a ≠ 0) :
    RealComp o (fun a => (f a)⁻¹) := by
  simpa only [one_div] using RealComp.one.div hf h

@[orac_rule]
theorem RealComp.div_const (hf : RealComp o f)
    (hx : RealComp o (fun _ : α => x)) :
    RealComp o (fun a => f a / x) := by
  by_cases h : x = 0
  · subst x; simp only [div_zero]; orac
  exact hf.div hx (fun _ => h)

@[orac_atom]
theorem RealComp.inv_const (hx : RealComp o (fun _ : Unit => x)) :
    RealComp o (fun _ : Unit => x⁻¹) := by
  simpa only [one_div] using RealComp.one.div_const hx

@[orac_rule]
theorem Leo.sqrt (hf : Leo o f) : Leo o (fun a => √(f a)) := by
  have e (x y : ℝ) : x < √y ↔ x < 0 ∨ x ^ 2 < y := by
    by_cases h : x < 0
    · exact iff_of_true (h.trans_le (Real.sqrt_nonneg _)) (.inl h)
    · simpa [h] using Real.lt_sqrt (y := y) (not_lt.mp h)
  simp only [Leo, e]; orac [hf]

@[orac_rule]
theorem Upper.sqrt (hf : Upper o f) : Upper o (fun a => √(f a)) := by
  have e (x y : ℝ) : √x < y ↔ 0 < y ∧ x < y ^ 2 := by
    by_cases h : 0 < y
    · simpa [h] using Real.sqrt_lt' (x := x) h
    · exact iff_of_false (not_lt.mpr ((not_lt.mp h).trans (Real.sqrt_nonneg _))) (h ·.1)
  simp only [Upper, e]; orac [hf]

@[orac_rule]
theorem RealComp.sqrt (hf : RealComp o f) : RealComp o (fun a => √(f a)) :=
  ⟨hf.leo.sqrt, hf.upper.sqrt⟩

theorem Leo.mul (hf : Leo o f) (hg : RealComp o g) (h : ∀ a, 0 ≤ g a) :
    Leo o (fun a => f a * g a) :=
  hf.map (φ := fun a x => x * g a) (RealComp.leo (by orac [hg]))
    (fun a _ _ hx => mul_le_mul_of_nonneg_right hx (h a))
    (fun _ => continuous_id.mul continuous_const)

@[orac_rule]
theorem Leo.ite {p : α → Prop} [DecidablePred p]
    (hp : Dec o p) (hf : Leo o f) (hg : Leo o g) :
    Leo o (fun a => if p a then f a else g a) := by
  refine CE.of_eq (p := fun t =>
    p t.1 ∧ (t.2 : ℝ) < f t.1 ∨ ¬p t.1 ∧ (t.2 : ℝ) < g t.1) (by orac [hp, hf, hg]) ?_
  intro t; by_cases h : p t.1 <;> simp [h]

theorem Upper.mul (hf : Upper o f) (hg : RealComp o g) (h : ∀ a, 0 ≤ g a) :
    Upper o (fun a => f a * g a) :=
  hf.map (φ := fun a x => x * g a) (RealComp.upper (by orac [hg]))
    (fun a _ _ hx => mul_le_mul_of_nonneg_right hx (h a))
    (fun _ => continuous_id.mul continuous_const)

@[orac_rule]
theorem Upper.ite {p : α → Prop} [DecidablePred p]
    (hp : Dec o p) (hf : Upper o f) (hg : Upper o g) :
    Upper o (fun a => if p a then f a else g a) := by
  refine CE.of_eq (p := fun t =>
    p t.1 ∧ f t.1 < t.2 ∨ ¬p t.1 ∧ g t.1 < t.2) (by orac [hp, hf, hg]) ?_
  intro t; by_cases h : p t.1 <;> simp [h]

@[orac_rule]
theorem RealComp.ite {p : α → Prop} [DecidablePred p]
    (hp : Dec o p) (hf : RealComp o f) (hg : RealComp o g) :
    RealComp o (fun a => if p a then f a else g a) :=
  ⟨Leo.ite hp hf.leo hg.leo, Upper.ite hp hf.upper hg.upper⟩

example (hf : Upper o f) (hx : RealComp o (fun _ : Unit => x)) :
    CE o (fun a => ∃ n : ℕ, √(f a) < (1 - x) ^ n / 2 + 3) := by
  orac [hf, hx]

/-- Compute strict approximations from below, for any computable error budget. -/
theorem RealComp.approx (hf : RealComp o f) {ε : α → ℝ} (hε : Leo o ε) (hpos : ∀ a, 0 < ε a) :
    ∃ q : α → ℚ, Comp o q ∧ ∀ a, f a - ε a < q a ∧ (q a : ℝ) < f a :=
  CE.choose (p := fun a q => f a - ε a < (q : ℚ) ∧ (q : ℝ) < f a)
    (by orac [hf, hε]) fun a => exists_rat_btwn (sub_lt_self _ (hpos a))

/-- Approximation criterion; no requirement of monotonicity or rate. -/
theorem Leo.of_limit {u : α → ℕ → ℝ} (hu : Leo o (Function.uncurry u))
    (h : ∀ a n, u a n ≤ f a) (ht : ∀ a, Tendsto (u a) atTop (𝓝 (f a))) :
    Leo o f := by
  refine CE.of_eq (p := fun t => ∃ n, (t.2 : ℝ) < u t.1 n) (by orac [hu]) ?_
  rintro ⟨a, x⟩
  exact ⟨fun ⟨n, hx⟩ => hx.trans_le (h a n), fun hx =>
    ((ht a).eventually (lt_mem_nhds hx)).exists⟩

theorem Upper.of_limit {u : α → ℕ → ℝ} (hu : Upper o (Function.uncurry u))
    (h : ∀ a n, f a ≤ u a n) (ht : ∀ a, Tendsto (u a) atTop (𝓝 (f a))) :
    Upper o f := by
  refine CE.of_eq (p := fun t => ∃ n, u t.1 n < t.2) (by orac [hu]) ?_
  rintro ⟨a, x⟩
  exact ⟨fun ⟨n, hx⟩ => (h a n).trans_lt hx, fun hx =>
    ((ht a).eventually (gt_mem_nhds hx)).exists⟩

theorem RealComp.of_approx {u : α → ℕ → ℝ} {ε : ℕ → ℝ}
    (hu : RealComp o (Function.uncurry u)) (hε : Upper o ε)
    (ht : Tendsto ε atTop (𝓝 0)) (h : ∀ a n, |u a n - f a| ≤ ε n) :
    RealComp o f := by
  have t a : Tendsto (u a) atTop (𝓝 (f a)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (h a) ht)
  constructor
  · refine Leo.of_limit (u := fun a n => u a n - ε n) (by orac [hu, hε])
      (fun a n => ?_) (fun a => by simpa using (t a).sub ht)
    exact sub_le_comm.mp (abs_le.mp (h a n)).2
  · refine Upper.of_limit (u := fun a n => u a n + ε n) (by orac [hu, hε])
      (fun a n => ?_) (fun a => by simpa using (t a).add ht)
    rw [← sub_le_iff_le_add']
    simpa only [neg_sub] using neg_le.mp (abs_le.mp (h a n)).1

/-! ## Cut oracles -/

theorem RealComp.of_lower (hf : Dec o (fun t : α × ℚ => (t.2 : ℝ) < f t.1)) :
    RealComp o f := by
  refine ⟨hf.ce, CE.of_eq (p := fun t => ∃ q : ℚ, q < t.2 ∧ ¬(q : ℝ) < f t.1)
    (by orac [hf]) ?_⟩
  rintro ⟨a, r⟩
  constructor
  · exact fun ⟨_, h, k⟩ => (not_lt.mp k).trans_lt (Rat.cast_lt.mpr h)
  · intro h
    obtain ⟨q, hq, k⟩ := exists_rat_btwn h
    exact ⟨q, Rat.cast_lt.mp k, not_lt.mpr hq.le⟩

theorem Leo.jump (hf : Leo o f) : RealComp (jump o) f :=
  .of_lower hf.ce.jump

theorem Upper.jump (hf : Upper o f) : RealComp (jump o) f := by
  simpa using hf.neg.jump.neg

theorem RealComp.lower (hx : RealComp o (fun _ : Unit => x)) :
    Dec o (fun q : ℚ => (q : ℝ) < x) := by
  by_cases h : ∃ r : ℚ, x = r
  · obtain ⟨r, rfl⟩ := h
    simp only [Rat.cast_lt]; orac
  constructor
  · orac [hx]
  · exact CE.of_eq (p := fun q : ℚ => x < (q : ℝ)) (by orac [hx]) fun q => by
      rw [not_lt, lt_iff_le_and_ne, and_iff_left (fun e => h ⟨q, e⟩)]

/-- For a fixed real, computing it is equivalent to deciding its strict lower cut.
(This uses a nonuniform case split on rationality.) -/
theorem RealComp.cut_iff :
    Comp o (Cut x) ↔ RealComp o (fun _ : Unit => x) := by
  constructor
  · intro h
    apply RealComp.of_lower
    exact Dec.of_eq (p := fun t => Cut x (encode t.2) = 1) (by orac [h])
      fun _ => by simp [Cut]
  · intro h
    unfold Cut
    orac [h.lower]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Computation.Randomness

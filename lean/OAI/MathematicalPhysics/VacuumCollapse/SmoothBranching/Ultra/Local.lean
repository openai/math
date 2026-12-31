module

public meta import Lean.LabelAttribute
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Levels
public import OAI.MathematicalPhysics.VacuumCollapse.Attributes

/-!
# Predicates in the language of `Ev` and `Std`

This file gives two kinds of support for external predicates:

* **Locality**: formulas using `Std` at levels k and higher (even of uncountable types)
  and arbitrary parameters enjoy induction etc. at level k.
* **Shiftability**: formulas using `Std` at a single level on countable types only,
  and no nonstandard parameters, can transfer from level 0 to any level k.

Here, as usual, a formula is built from logical connectives (e.g. `∧`), quantifiers over
fixed sorts (`Hy α`), and atoms applied to pointwise terms; e.g. `Ev (p (f x) y)` when
`p` and `f` are ground-level constants. Arbitrary parameters means also allowing such
constants to be arbitrary families.

## Locality

Suppose we want induction over level-`k` standard natural numbers, with a predicate
that isn't just an internal atom (`Ev`) but can also use quantification over families
and even `Std` (at level `k` and higher). We introduce the class of predicates *local
at level k*, which includes these (see tactic `show_local`). Local predicates support:

* `Local.induction` — induction as above
* `Local.standardize` — agreement with an internal predicate on level-`k` standard inputs
* `Local.congr` — truth respects `Ev` equality
* `Local.selector` — choosing witnesses by a `LocalFun` (can be used in local predicates)
* `Local.choose` — choosing witnesses on `Std k` inputs by an internal function
* `Local.chain` — dependent choice assembled into an internal sequence
* `LocalFun.iterate` — iterating a `LocalFun`, indexed by `Std k` naturals

For example:

```
example {k : ℕ} {P : Hy ℕ → Hy ℕ → Prop} {f : Hy ℕ → Hy ℕ}
    (hp : Local₂ k P) (hf : LocalFun k f) :
    Local k (fun x : Hy ℕ => ∀ y : Hy ℕ, Std k y → P y (f x) ∨ Ev (x + y ≤ f x)) := by
  show_local [hp, hf]
```

Morally this is all Łoś: split the index at level k, decomposing the nonstandard
model into an ultraproduct over prefix indices of entire nonstandard models
(the "fibers"). Within each, `Std k` corresponds to ordinary standardness.
Local predicates are represented in the ultraproduct by predicates on the fibers.

## Shiftability

For fixed ground types, closed formulas built from `Ev`, family quantifiers (even of
uncountable types), logic, and `Std` on countable types at *one* level k transfer from
level 0 to any level k. Even if there is a parameter, level-0 truth at constant parameters
determines level-k truth at all level-k standard parameters.

This is `Shiftable.transfer`. The `show_shiftable` tactic is for verifying applicability.

```
example : Shiftable (fun k (x : Hy (ℕ → ℕ)) =>
    ∃ y : Hy ℕ, ∀ n : Hy ℕ, Std k n → Ev (x n ≤ y)) := by
  show_shiftable
```

For the proof we represent truth via countably many observations: with a parameter
(even nonstandard), the formula is equivalent to a standard test on the level-k
*trace* of these observations. When one parameter is existentially quantified out,
a proposed trace is realizable iff its every level-k standard finite prefix is realizable
(by overspill). Thus we need only test realizability of finite words. Importantly the
observations and tests produced by this inductive procedure are ground level (“standard”
in the ordinary sense), *independent of k*.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

public section
noncomputable section

open Filter Frame

variable {k l : ℕ} {α β γ : Hy (Type*)} {A : Type*}

/-- Conditional truth. -/
private def atLevel (k : ℕ) (i : UIdx) (p : Hy Prop) : Prop :=
  ∀ᶠ j in (given k i : Filter _), @p j

private theorem ev_atLevel {p : Hy Prop} :
    Ev (atLevel k inferInstance p) ↔ Ev p := ev_given k

/-- Operator respecting the conditional germ relations at level k. -/
private def Compatible (k : ℕ) (f : Family α → Family β) : Prop :=
  ∀ (i : UIdx) (x y : Family α), atLevel k i (x = y) → atLevel k i (f x = f y)

/-- A predicate on families which is *local at level k*: its truth is representable
by an operator assigning truth values locally over the fibers, respecting the conditional
germ relations. Use `show_local` for predicates in the language of internal atoms and
`Std` at levels k and higher. -/
def Local (k : ℕ) (P : Family α → Prop) : Prop :=
  ∃ p : Family α → Hy Prop, Compatible k p ∧ ∀ x, P x ↔ Ev (p x)

/-- An operator between families which is local at level k. Equivalently, its graph
(using `Ev` for equality) is local at level k. -/
def LocalFun (k : ℕ) (f : Family α → Family β) : Prop :=
  ∃ g : Family α → Family β, Compatible k g ∧ ∀ x, Ev (f x = g x)

abbrev Local₂ (k : ℕ) (R : Family α → Family β → Prop) :=
  Local k (fun z : Family (α × β) => R z.1 z.2)

abbrev LocalFun₂ (k : ℕ) (f : Family α → Family β → Family γ) :=
  LocalFun k (fun z : Family (α × β) => f z.1 z.2)

variable {P Q : Family α → Prop} {f g : Family α → Family β}

private theorem atLevel.mono {i : UIdx} {p q : Hy Prop} (h : atLevel k i p)
    (hpq : ∀ [UIdx], p → q) : atLevel k i q :=
  Filter.Eventually.mono h @hpq

private theorem atLevel.and {i : UIdx} {p q : Hy Prop} (hp : atLevel k i p)
    (hq : atLevel k i q) : atLevel k i (p ∧ q) :=
  Filter.Eventually.and hp hq

private theorem nest (h : k ≤ l) {i : UIdx} {p : Hy Prop} :
    atLevel k i (atLevel l inferInstance p) ↔ atLevel k i p := by
  change {j | @p j} ∈ (given k i).bind (given l) ↔ {j | @p j} ∈ given k i
  rw [given_bind h]

namespace Compatible

private theorem mono (h : Compatible l f) (hle : k ≤ l) : Compatible k f :=
  fun _ x y e =>
    (nest hle).mp (((nest hle).mpr e).mono (h inferInstance x y))

private theorem congr (h : Compatible k f) {x y : Family α} (e : Ev (x = y)) :
    Ev (f x = f y) :=
  (ev_atLevel (k := k)).mp (((ev_atLevel (k := k)).mpr e).mono (h inferInstance x y))

private theorem localFun (h : Compatible k f) : LocalFun k f :=
  ⟨_, h, fun _ => .of_forall rfl⟩

private theorem internal (t : Family (α → β)) : Compatible k (fun x => t x) :=
  fun _ _ _ e => e.mono (congrArg t)

end Compatible

namespace LocalFun

theorem mono (h : LocalFun l f) (hle : k ≤ l) : LocalFun k f := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, hr.mono hle, e⟩

theorem of_eq (h : LocalFun k f) (e : ∀ x, Ev (f x = g x)) : LocalFun k g := by
  obtain ⟨r, hr, w⟩ := h
  exact ⟨r, hr, fun x =>
    ((e x).and (w x)).mono (fun t => t.1.symm.trans t.2)⟩

theorem congr (h : LocalFun k f) {x y : Family α} (e : Ev (x = y)) : Ev (f x = f y) := by
  obtain ⟨r, hr, w⟩ := h
  filter_upwards [w x, hr.congr e, w y] with i hx he hy
  exact hx.trans (he.trans hy.symm)

theorem internal (t : Family (α → β)) : LocalFun k (fun x : Family α => t x) :=
  (Compatible.internal t).localFun

theorem comp (h : LocalFun k f) {t : Family γ → Family α} (ht : LocalFun k t) :
    LocalFun k (fun z => f (t @z)) := by
  obtain ⟨r, hr, er⟩ := h
  obtain ⟨s, hs, es⟩ := ht
  refine ⟨fun z => r (s z), fun i z w e => hr i (s z) (s w) (hs i z w e), ?_⟩
  intro z
  filter_upwards [er (t z), hr.congr (es z)] with i e e'
  exact e.trans e'

theorem pair (h : LocalFun k f) {t : Family α → Family γ} (ht : LocalFun k t) :
    LocalFun k (fun x => (f @x, t @x)) := by
  obtain ⟨r, hr, er⟩ := h
  obtain ⟨s, hs, es⟩ := ht
  exact ⟨fun z => (r z, s z),
    fun i x y e => ((hr i x y e).and (hs i x y e)).mono fun t => Prod.ext t.1 t.2,
    fun z => ((er z).and (es z)).mono fun t => Prod.ext t.1 t.2⟩

end LocalFun

namespace Local

theorem mono (h : Local l P) (hle : k ≤ l) : Local k P := by
  obtain ⟨r, hr, e⟩ := h
  exact ⟨r, hr.mono hle, e⟩

theorem of_iff (h : Local k P) (e : ∀ x, P x ↔ Q @x) : Local k Q := by
  have eq : P = Q := funext fun x => propext (e x)
  rwa [← eq]

theorem congr (h : Local k P) {x y : Family α} (e : Ev (x = y)) : P x ↔ P y := by
  obtain ⟨_, hr, w⟩ := h
  rw [w, w]
  exact eventually_congr ((hr.congr e).mono fun h => Iff.of_eq h)

theorem ev (p : Family (α → Prop)) : Local k (fun x : Family α => Ev (p x)) :=
  ⟨_, Compatible.internal p, fun _ => Iff.rfl⟩

theorem const (a : Prop) : Local k (fun _ : Family α => a) :=
  (ev (fun _ => a)).of_iff fun _ => ev_const

theorem comp (h : Local k P) {t : Family β → Family α} (ht : LocalFun k t) :
    Local k (fun y => P (t @y)) := by
  obtain ⟨r, hr, er⟩ := h
  obtain ⟨s, hs, es⟩ := ht
  refine ⟨fun y => r (s y), fun i x y e => hr i (s x) (s y) (hs i x y e), ?_⟩
  intro y
  exact (er (t y)).trans (eventually_congr ((hr.congr (es y)).mono fun h => Iff.of_eq h))

theorem and (h : Local k P) (h' : Local k Q) : Local k (fun x => P @x ∧ Q @x) := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := h'
  exact ⟨fun x => p x ∧ q x,
    fun i x y e => ((hp i x y e).and (hq i x y e)).mono fun t => congrArg₂ And t.1 t.2,
    fun x => (and_congr (ep x) (eq x)).trans ev_and.symm⟩

theorem not (h : Local k P) : Local k (fun x => ¬P @x) := by
  obtain ⟨p, hp, ep⟩ := h
  exact ⟨fun x => ¬p x,
    fun i x y e => (hp i x y e).mono (congrArg Not),
    fun x => (not_congr (ep x)).trans ev_not.symm⟩

theorem or (h : Local k P) (h' : Local k Q) : Local k (fun x => P @x ∨ Q @x) :=
  (h.not.and h'.not).not.of_iff fun _ => (not_congr not_or.symm).trans not_not

theorem imp (h : Local k P) (h' : Local k Q) : Local k (fun x => P @x → Q @x) :=
  (h.not.or h').of_iff fun _ => imp_iff_not_or.symm

theorem iff (h : Local k P) (h' : Local k Q) : Local k (fun x => P @x ↔ Q @x) :=
  ((h.imp h').and (h'.imp h)).of_iff fun _ => iff_iff_implies_and_implies.symm

/-- Local choice of a witness whenever one exists. The selection function need not be
internal, but can itself be used in local formulas. -/
theorem selector [Nonempty (Family β)] (R : Family α → Family β → Prop)
    (h : Local₂ k R) :
    ∃ f : Family α → Family β, LocalFun k f ∧ ∀ x, (∃ y, R x y) → R x (f x) := by
  obtain ⟨p, hp, ep⟩ := h
  have he (x : Family α) (y : Family β) : R x y ↔ Ev (p (x, y)) := ep (x, y)
  -- Make the choice in each fiber separately. The conditional germ of the input must
  -- determine the choice; we use the conditional truth value of the representing predicate.
  let T (i : UIdx) (x : Family α) (y : Family β) := atLevel k i (p (x, y))
  let pick (i : UIdx) (x : Family α) : Family β := @Classical.epsilon _ _ (T i x)
  let f (x : Family α) : Family β := pick inferInstance x
  have ef (i : UIdx) (x : Family α) : atLevel k i (f x = pick i x) := by
    filter_upwards [fiber_mem_given _ _] with j hj
    simp only [f, pick, T, atLevel, given_eq_of_mem hj]
  refine ⟨f, Compatible.localFun ?_, ?_⟩
  · intro i x x' e
    have eq : T i x = T i x' := by
      funext y
      have e' := hp i (x, y) (x', y) (e.mono fun h => Prod.ext h rfl)
      exact propext (eventually_congr (e'.mono fun h => Iff.of_eq h))
    exact ((ef i x).and (ef i x')).mono fun [j : UIdx] h =>
      h.1.trans ((congrFun (congrArg Classical.epsilon eq) j).trans h.2.symm)
  · rintro x ⟨y, hy⟩
    apply (he _ _).mpr
    refine (ev_atLevel (k := k)).mp (((ev_atLevel (k := k)).mpr ((he _ _).mp hy)).mono ?_)
    intro i hi
    have hw : T i x (pick i x) := Classical.epsilon_spec (show ∃ y, T i x @y from ⟨@y, hi⟩)
    have e := hp i (x, f x) (x, pick i x) ((ef i x).mono fun h => Prod.ext rfl h)
    exact (e.and hw).mono fun h => h.1.mpr h.2

variable {R : Family α → Family β → Prop}

theorem ex (h : Local k (fun z : Family (α × β) => R z.1 z.2)) :
    Local k (fun x => ∃ y, R @x @y) := by
  by_cases hn : Nonempty (Family β)
  · obtain ⟨f, hf, hw⟩ := selector (R := R) h
    exact (h.comp ((LocalFun.internal id).pair hf)).of_iff fun x =>
      ⟨fun hx => ⟨f x, hx⟩, hw x⟩
  · exact (const False).of_iff fun _ =>
      ⟨False.elim, fun ⟨y, _⟩ => hn ⟨y⟩⟩

theorem all (h : Local k (fun z : Family (α × β) => R z.1 z.2)) :
    Local k (fun x => ∀ y, R @x @y) :=
  (ex (R := fun x y => ¬R x y) h.not).not.of_iff fun _ =>
    not_exists.trans (forall_congr' fun _ => not_not)

private theorem std_given {x : Hy A} :
    Std k x ↔ Ev (∃ a, ∀ᶠ j in (given k inferInstance : Filter _), @x j = a) := by
  let p : Hy (A → Prop) := fun a => x = a
  change _ ↔ Ev (∃ a, condition k p a)
  rw [std_condition.ev_exists]
  constructor
  · exact fun hx => ⟨x, hx, (condition_iff hx).mpr (.of_forall rfl)⟩
  · rintro ⟨a, ha, h⟩
    have he : Ev (x = a) := (condition_iff (p := p) ha).mp h
    exact ha.congr (he.mono fun h => h.symm)

theorem std : Local k (fun x : Hy A => Std k x) := by
  refine ⟨fun x => ∃ a, atLevel k inferInstance (x = a), ?_, fun x => std_given⟩
  intro i x y e
  filter_upwards [fiber_mem_given _ _] with j hj
  dsimp only [atLevel]
  rw [given_eq_of_mem hj]
  exact propext (exists_congr fun a => eventually_congr
    (e.mono fun h => eq_iff_eq_cancel_right.mpr h))

end Local

namespace LocalFun

theorem graph (h : LocalFun k f) :
    Local k (fun z : Family (α × β) => Ev (f z.1 = z.2)) :=
  (Local.ev (fun z : β × β => z.1 = z.2)).comp
    ((h.comp (internal Prod.fst)).pair (internal Prod.snd))

theorem of_graph (h : Local k (fun z : Family (α × β) => Ev (f z.1 = z.2))) :
    LocalFun k f := by
  by_cases hn : Nonempty (Family β)
  · obtain ⟨_, hg, e⟩ := Local.selector (R := fun x y => Ev (f x = y)) h
    exact hg.of_eq fun x =>
      (e x ⟨f x, .of_forall rfl⟩).mono (fun he => he.symm)
  · exact ⟨f, fun _ x => (hn ⟨f x⟩).elim, fun x => (hn ⟨f x⟩).elim⟩

/-- Any local function agrees with an internal one on level-k standard inputs. -/
theorem trace {f : Hy A → Family β} (h : LocalFun k f) :
    ∃ t : Family (A → β), ∀ x : Hy A, Std k x → Ev (f x = t x) := by
  obtain ⟨g, hg, e⟩ := h
  let t : Family (A → β) := fun a => g a
  refine ⟨t, fun x hx => (ev_atLevel (k := k)).mp ?_⟩
  refine (((ev_atLevel (k := k)).mpr (e x)).and (Local.std_given.mp hx)).mono ?_
  rintro i ⟨hfg, a, ha⟩
  change atLevel k i (x = a) at ha
  exact (hfg.and ((hg i x a ha).and ha)).mono fun q =>
    q.1.trans (q.2.1.trans (congrArg t q.2.2.symm))

/-- Iterate a local operation with level-k standard naturals indexing the iteration. -/
theorem iterate {f : Family (ℕ × α) → Family α} (h : LocalFun k f) (x : Family α) :
    ∃ s : Family (ℕ → α),
      Ev (s 0 = x) ∧ ∀ n : Hy ℕ, Std k n → Ev (s (n + 1) = f (n, s n)) := by
  obtain ⟨g, hg, e⟩ := h
  let seq : ℕ → Family α := Nat.rec x (fun n y => g (n, y))
  let s : Family (ℕ → α) := fun n => seq n
  refine ⟨s, .of_forall rfl, fun n hn => (ev_atLevel (k := k)).mp ?_⟩
  refine (((ev_atLevel (k := k)).mpr (e (n, s n))).and (Local.std_given.mp hn)).mono ?_
  rintro i ⟨hfg, m, hm⟩
  change atLevel k i (n = m) at hm
  have eg := hg i (n, s n) (m, s m) (hm.mono fun h => Prod.ext h (congrArg s h))
  exact (hm.and (eg.and hfg)).mono fun q =>
    (congrArg (fun u => s (u + 1)) q.1).trans (q.2.2.trans q.2.1).symm

end LocalFun

namespace Local

/-- Choice over standard inputs, with an internal selector. -/
theorem choose [Nonempty (Family β)] (R : Hy A → Family β → Prop)
    (h : Local₂ k R) :
    ∃ t : Family (A → β), ∀ x : Hy A, Std k x → (∃ y, R x y) → R x (t x) := by
  obtain ⟨f, hf, hw⟩ := selector (R := R) h
  obtain ⟨t, e⟩ := hf.trace
  exact ⟨t, fun x hx hr =>
    (h.congr (x := (x, f x)) (y := (x, t x)) ((e x hx).mono fun h => Prod.ext rfl h)).mp (hw x hr)⟩

/-- Dependent choice, with the choices assembled into an internal sequence. -/
theorem chain (R : Hy ℕ → Family α → Family α → Prop)
    (h : Local k (fun z : Family ((ℕ × α) × α) => R z.1.1 z.1.2 z.2)) (x : Family α) :
    ∃ s : Family (ℕ → α), Ev (s 0 = x) ∧
      ∀ n : Hy ℕ, Std k n → (∃ y, R n (s n) y) → R n (s n) (s (n + 1)) := by
  have : Nonempty (Family α) := ⟨x⟩
  obtain ⟨f, hf, hw⟩ := selector (R := fun (z : Family (ℕ × α)) y => R z.1 z.2 y) h
  obtain ⟨s, es, e⟩ := hf.iterate x
  exact ⟨s, es, fun n hn hr =>
    (h.congr (x := ((n, s n), s (n + 1))) (y := ((n, s n), f (n, s n)))
      ((e n hn).mono fun h => Prod.ext rfl h)).mpr (hw (n, s n) hr)⟩

theorem standardize {P : Hy A → Prop} (h : Local k P) :
    ∃ p : Hy (A → Prop), Std k p ∧ ∀ x : Hy A, Std k x → (P x ↔ Ev (p x)) := by
  obtain ⟨r, hr, e⟩ := h
  obtain ⟨t, ht⟩ := hr.localFun.trace
  refine ⟨condition k t, std_condition, fun x hx => ?_⟩
  rw [condition_iff hx, e]
  exact eventually_congr ((ht x hx).mono fun h => Iff.of_eq h)

theorem induction {P : Hy ℕ → Prop} (h : Local k P) (h0 : P 0)
    (hs : ∀ n : Hy ℕ, Std k n → P n → P (n + 1)) :
    ∀ n : Hy ℕ, Std k n → P n := by
  obtain ⟨p, hp, e⟩ := h.standardize
  have hbase := (e 0 (Std.const _)).mp h0
  have hall := std_induction hp hbase fun n hn h =>
    (e (n + 1) (hn.map Nat.succ)).mp (hs n hn ((e n hn).mpr h))
  exact fun n hn => (e n hn).mpr (hall.all n)

end Local

private theorem atLevel_zero {i : UIdx} {p : Hy Prop} : atLevel 0 i p ↔ Ev p := by
  unfold atLevel
  rw [given_zero]
  rfl

theorem local_zero_iff :
    Local 0 P ↔ (∀ x y : Family α, Ev (x = y) → P x → P y) := by
  refine ⟨fun h _ _ e => (h.congr e).mp, fun h => ?_⟩
  refine ⟨fun x => P x, ?_, fun _ => ev_const.symm⟩
  intro i x y e
  have e' := atLevel_zero.mp e
  exact atLevel_zero.mpr (ev_const.mpr
    (propext ⟨h _ _ e', h _ _ (e'.mono (fun he => he.symm))⟩))

theorem localFun_zero_iff :
    LocalFun 0 f ↔ (∀ x y : Family α, Ev (x = y) → Ev (f x = f y)) := by
  refine ⟨fun h _ _ => h.congr, fun h => Compatible.localFun ?_⟩
  exact fun _ x y e => atLevel_zero.mpr (h x y (atLevel_zero.mp e))

namespace LocalTactic

/-! ### Locality tactic -/

-- The following deduction rules are stated in a form that `mkAppM` can partially apply,
-- followed by `MVarId.apply` to fill in the rest by higher-order pattern unification.

theorem ev_comp {p : Family α → Hy Prop} (h : LocalFun k p) :
    Local k (fun x => Ev (@p @x)) :=
  (Local.ev id).comp h

theorem std_comp {t : Family α → Hy A} (h : LocalFun k t) (hle : k ≤ l) :
    Local k (fun x => Std l (@t @x)) :=
  (Local.std.mono hle).comp h

theorem pred (h : Local l P) (k : ℕ) (δ : Hy (Type*))
    (s : Family δ → Family α) (hs : LocalFun k s) (hle : k ≤ l) :
    Local k (fun x => P (@s @x)) :=
  (h.mono hle).comp hs

theorem func (h : LocalFun l f) (k : ℕ) (δ : Hy (Type*))
    (s : Family δ → Family α) (hs : LocalFun k s) (hle : k ≤ l) :
    LocalFun k (fun x => @f (@s @x)) :=
  (h.mono hle).comp hs

theorem factor (k : ℕ) (s : Family α → Family β)
    (t : Family α → Family β → Family γ) (hs : LocalFun k s) (ht : LocalFun₂ k t) :
    LocalFun k (fun x => @t @x (@s @x)) :=
  LocalFun.comp ht ((LocalFun.internal id).pair hs)

theorem pointwise (k : ℕ) (u : Family (α → β)) :
    LocalFun k (fun x => u x) :=
  LocalFun.internal u

end LocalTactic

end

/-! ### Shiftability -/

noncomputable section

open Filter

variable {α β I J : Type*} {k : ℕ}

private structure Trace (k : ℕ) (p z : Hy (I → Prop)) : Prop where
  std : Std k z
  matches_on : ∀ i : Hy I, Std k i → (Ev (p i) ↔ Ev (z i))

private lemma trace_condition (k : ℕ) (p : Hy (I → Prop)) : Trace k p (condition k p) :=
  ⟨std_condition, fun _ hi => (condition_iff hi).symm⟩

private lemma Trace.comp {p z : Hy (I → Prop)} (h : Trace k p z) (f : J → I) :
    Trace k (p ∘ f) (z ∘ f) :=
  ⟨h.std.map (· ∘ f), fun _ hj => h.matches_on _ (hj.map f)⟩

/-- A predicate family whose truth is uniformly represented by a test on the trace
of a countable list of observations. -/
def Shiftable (P : ℕ → Hy α → Prop) : Prop :=
  ∃ (t : α → ℕ → Prop) (F : (ℕ → Prop) → Prop),
    ∀ k (x : Hy α) (z : Hy (ℕ → Prop)), Trace k (t x) z → (P k x ↔ Ev (F z))

abbrev Shiftable₂ (R : ℕ → Hy α → Hy β → Prop) :=
  Shiftable (fun k (z : Hy (α × β)) => R k z.1 z.2)

namespace Shiftable

variable {P Q : ℕ → Hy α → Prop}

/-- Transfer from level zero to any level, with level-standard parameters of
arbitrary type (even uncountable). Both directions. -/
theorem transfer (h : Shiftable P) (k : ℕ) (x : Hy α) (hx : Std k x) :
    P k x ↔ Ev ((fun a : α => P 0 a) x) := by
  obtain ⟨t, F, e⟩ := h
  have e₀ (a : α) : F (t a) ↔ P 0 a :=
    ((e 0 a (t a) ⟨Std.const _, fun _ _ => .rfl⟩).trans ev_const).symm
  exact (e k x (t x) ⟨hx.map _, fun _ _ => .rfl⟩).trans
    (ev_iff.mp (.of_forall (e₀ _)))

private theorem of_countable [Countable I] (t : α → I → Prop) (F : (I → Prop) → Prop)
    (h : ∀ k (x : Hy α) (z : Hy (I → Prop)), Trace k (t x) z → (P k x ↔ Ev (F z))) :
    Shiftable P := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat I
  refine ⟨fun a => Function.extend f (t a) (fun _ => False),
    fun z => F (z ∘ f), fun k x z hz => h k x (z ∘ f) ?_⟩
  simpa only [Function.comp_def, hf.extend_apply] using hz.comp f

theorem of_iff (hp : Shiftable P) (e : ∀ k (x : Hy α), P k x ↔ Q k x) :
    Shiftable Q := by
  have : P = Q := funext fun k => funext fun x => propext (e k x)
  rwa [← this]

theorem ev (p : α → Prop) : Shiftable (fun _ (x : Hy α) => Ev (p x)) :=
  ⟨fun a _ => p a, fun z => z 0, fun _ _ _ hz => hz.matches_on 0 (Std.const _)⟩

theorem const (p : Prop) : Shiftable (fun _ (_ : Hy α) => p) :=
  (ev (fun _ => p)).of_iff fun _ _ => ev_const

theorem comp (hp : Shiftable P) (f : β → α) :
    Shiftable (fun k (x : Hy β) => P k (f x)) := by
  obtain ⟨t, F, e⟩ := hp
  exact ⟨t ∘ f, F, fun k x => e k (f x)⟩

theorem std [Countable α] : Shiftable (fun k (x : Hy α) => Std k x) := by
  refine of_countable (fun x i => x = i) (fun z => ∃ i, z i) ?_
  intro k x z hz
  rw [hz.std.ev_exists]
  exact ⟨fun hx => ⟨x, hx, (hz.matches_on x hx).mp (.of_forall rfl)⟩,
    fun ⟨i, hi, h⟩ => hi.congr (((hz.matches_on i hi).mpr h).mono fun e => e.symm)⟩

theorem not (hp : Shiftable P) : Shiftable (fun k x => ¬P k @x) := by
  obtain ⟨t, F, e⟩ := hp
  exact ⟨t, fun z => ¬F z, fun k x z hz => (not_congr (e k x z hz)).trans ev_not.symm⟩

theorem and (hp : Shiftable P) (hq : Shiftable Q) :
    Shiftable (fun k x => P k @x ∧ Q k @x) := by
  obtain ⟨t, F, e⟩ := hp
  obtain ⟨t', F', e'⟩ := hq
  exact of_countable (fun a => Sum.elim (t a) (t' a))
    (fun z => F (z ∘ Sum.inl) ∧ F' (z ∘ Sum.inr)) fun k x z hz =>
      (and_congr (e k x _ (hz.comp Sum.inl)) (e' k x _ (hz.comp Sum.inr))).trans ev_and.symm

theorem or (hp : Shiftable P) (hq : Shiftable Q) :
    Shiftable (fun k x => P k @x ∨ Q k @x) :=
  (hp.not.and hq.not).not.of_iff fun _ _ => (not_congr not_or.symm).trans not_not

theorem imp (hp : Shiftable P) (hq : Shiftable Q) :
    Shiftable (fun k x => P k @x → Q k @x) :=
  (hp.not.or hq).of_iff fun _ _ => imp_iff_not_or.symm

theorem iff (hp : Shiftable P) (hq : Shiftable Q) :
    Shiftable (fun k x => P k @x ↔ Q k @x) :=
  ((hp.imp hq).and (hq.imp hp)).of_iff fun _ _ => iff_iff_implies_and_implies.symm

private abbrev Word := Σ n : ℕ, Fin (n + 1) → Prop

private def cut (z : ℕ → Prop) (n : ℕ) : Word := ⟨n, fun i => z i⟩

private def agrees (r : ℕ → Prop) (w : Word) : Prop :=
  ∀ i : Fin (w.1 + 1), r i ↔ w.2 i

private lemma agrees_cut (r z : ℕ → Prop) (n : ℕ) :
    agrees r (cut z n) ↔ ∀ i ≤ n, r i ↔ z i :=
  ⟨fun h i hi => h ⟨i, Nat.lt_succ_iff.mpr hi⟩, fun h i => h i (Nat.lt_succ_iff.mp i.isLt)⟩

private lemma agrees_trace {r z : Hy (ℕ → Prop)} (h : Trace k r z)
    {n : Hy ℕ} (hn : Std k n) : Ev (agrees r (cut z n)) := by
  simp only [agrees_cut]
  apply ev_forall.mpr
  intro i
  exact ev_imp.mpr fun hi => ev_iff.mpr (h.matches_on i (hn.of_le hi))

variable {R : ℕ → Hy α → Hy β → Prop}

/-- Existential closure works because we can summarize the realizable countable
observations by countably many finite-prefix tests. -/
theorem ex (hr : Shiftable₂ R) : Shiftable (fun k x => ∃ y, R k @x @y) := by
  obtain ⟨t, F, e⟩ := hr
  let test (a : α) (w : Word) := ∃ b, agrees (t (a, b)) w
  let accepts (Z : Word → Prop) (z : ℕ → Prop) := F z ∧ ∀ n, Z (cut z n)
  refine of_countable test (fun Z => ∃ z, accepts Z z) ?_
  intro k x Z hZ
  rw [(hZ.std.map accepts).ev_exists]
  constructor
  · rintro ⟨y, hy⟩
    let z : Hy (ℕ → Prop) := condition k (t (x, y))
    have hz : Trace k (t (x, y)) z := trace_condition ..
    refine ⟨z, hz.std, ((e k (x, y) z hz).mp hy).and ?_⟩
    refine (hZ.std.map₂ hz.std (fun Z z n => Z (cut z n))).ev_forall.mpr fun n hn => ?_
    exact (hZ.matches_on _ (hz.std.map₂ hn cut)).mp
      ((agrees_trace hz hn).mono fun h => ⟨y, h⟩)
  · rintro ⟨z, hz, ha⟩
    have elim (n : Hy ℕ) (hn : Std k n) :
        Ev (∃ y, ∀ i ≤ n, t (x, y) i ↔ z i) :=
      ((hZ.matches_on _ (hz.map₂ hn cut)).mpr (ha.right.all n)).mono
        fun ⟨y, h⟩ => ⟨y, (agrees_cut _ _ _).mp h⟩
    obtain ⟨y, hy⟩ := std_sat (fun i y => t (x, y) i ↔ z i) elim
    exact ⟨y, (e k (x, y) z ⟨hz, fun i hi => ev_iff.mp (hy i hi)⟩).mpr ha.left⟩

theorem all (hr : Shiftable₂ R) : Shiftable (fun k x => ∀ y, R k @x @y) :=
  (ex (R := fun k x y => ¬R k x y) hr.not).not.of_iff fun _ _ =>
    not_exists.trans (forall_congr' fun _ => not_not)

variable {γ : Type*}

theorem comp₂ (hr : Shiftable₂ R) (f : γ → α) (g : γ → β) :
    Shiftable (fun k (x : Hy γ) => R k (f x) (g x)) :=
  hr.comp (fun x => (f x, g x))

theorem std_comp [Countable α] (f : β → α) :
    Shiftable (fun k (x : Hy β) => Std k (f x)) :=
  std.comp f

end Shiftable

end

/-! ### The tactics

Both tactics inspect formulas recursively. We unfold (and beta-eta-zeta normalize) the
predicate to detect a connective, quantifier, or atom, then apply the appropriate rule;
atoms and hints may need the rule to be specialized to terms extracted from the formula.
-/

meta section
open Lean Meta Elab Tactic
namespace LocalTactic
open scoped Attributes

/-- Locality and shiftability hints, see `show_local`. -/
scoped register_label_attr local_rule

private def normalize (e : Expr) (project := false) : CoreM Expr :=
  Core.transform e (post := fun
    | .letE _ _ v b _ => return .visit (b.instantiate1 v)
    | .mdata _ b => return .done b
    | e =>
      if e.isAppOfArity ``inferInstance 2 then return .done e.appArg!
      else if project && (e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3) &&
          e.appArg!.isAppOfArity ``Prod.mk 4 then
        return .done (if e.isAppOf ``Prod.fst then e.appArg!.appFn!.appArg! else e.appArg!.appArg!)
      else return if e.isHeadBetaTarget then .visit e.headBeta else .done e.eta)

private def replace (body src dst : Expr) : Expr :=
  body.replace fun e => if e == src then some dst else none

-- Does e (no loose bvars) mention the free variable x?

private def mentions (e x : Expr) : Bool := (e.abstract #[x]).hasLooseBVars

private structure Hint where
  proof : Name ⊕ Expr
  head : Expr
  kind : Name

/-- Index hints by predicate or function head (constant or fvar). Require this
to be syntactically visible in the statement. -/
private def hint? (p : Name ⊕ Expr) (type : Expr) : Option Hint := do
  let g := type.getForallBody
  let kind ← match g.getAppFn.constName? with
    | some ``Local | some ``Local₂ => some ``Local
    | some ``LocalFun | some ``LocalFun₂ => some ``LocalFun
    | some ``Shiftable | some ``Shiftable₂ => some ``Shiftable
    | _ => none
  let .app _ arg := g | none
  let head := arg.getLambdaBody.getAppFn
  guard (head.isConst || head.isFVar)
  return ⟨p, head, kind⟩

private def hints (es : Array Term) : TacticM (Array Hint) := do
  let mut hs := #[]
  for e in es do
    let p ← instantiateMVars (← elabTerm e none)
    let t ← instantiateMVars (← inferType p)
    if p.hasExprMVar || t.hasExprMVar then throwError "Metavariables in hint: {p}"
    let some h := hint? (.inr p) t | throwError "Not a locality hint: {t}"
    hs := hs.push h
  let env ← getEnv
  return hs ++ (← labelled `OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTactic.local_rule).filterMap (fun n => do
    hint? (.inl n) (← env.find? n).type)

private def unpack (g : Expr) : MetaM Expr := do
  if g.isAppOf ``Local₂ || g.isAppOf ``LocalFun₂ || g.isAppOf ``Shiftable₂ then
    return (← unfoldDefinition? g).getD g
  return g

/-- Projection paths into the input tuple used syntactically in the pattern. -/
private def paths (z e : Expr) : MetaM (List (List Bool)) := do
  let (_, ps) ← (e.forEachWhere (fun s => s.isAppOfArity ``Prod.fst 3 ||
    s.isAppOfArity ``Prod.snd 3) fun s =>
      if let some p := path s [] then modify (p :: ·) else pure () :
        StateT (List (List Bool)) MetaM Unit).run []
  return ps
where
  path : Expr → List Bool → Option (List Bool)
  | .app f s, p =>
    if f == z then some p
    else if f.isAppOfArity ``Prod.fst 2 then path s (false :: p)
    else if f.isAppOfArity ``Prod.snd 2 then path s (true :: p)
    else none
  | _, _ => none

private def withIndex {α : Type} (f : Expr → MetaM α) : MetaM α :=
  withLocalDecl `i .instImplicit (mkConst ``UIdx) f

/-- Fresh metavariable for each leaf. -/
private partial def tuple (t : Expr) (ps : List (List Bool)) : MetaM Expr := do
  if !ps.any (!·.isEmpty) then return ← mkFreshExprMVar t
  let (t₁, t₂) ← withIndex fun i => do
    let .forallE _ _ b _ ← whnf t | failure
    let (``Prod, #[A, B]) := (← whnf (b.instantiate1 i)).getAppFnArgs | failure
    return (← mkForallFVars #[i] A, ← mkForallFVars #[i] B)
  let split (j : Bool) := ps.filterMap fun
    | k :: ks => if k == j then some ks else none
    | [] => none
  let a ← tuple t₁ (split false)
  let b ← tuple t₂ (split true)
  withIndex fun i => do
    mkLambdaFVars #[i] (← mkAppM ``Prod.mk #[mkApp a i, mkApp b i])

private def Hint.keyMatches (h : Hint) (kind : Name) (head : Expr) : Bool :=
  h.kind == kind && if let some n := h.head.constName? then head.isConstOf n else head == h.head

/-- Match a hint's predicate or function against the given application. Infer leading
parameters and solve for the tuple input by matching arguments; use reducible
transparency (in particular we have β- and projection-reduction). -/
private def Hint.matchApp (h : Hint) (k x e : Expr) : MetaM (Expr × Expr) := do
  let p ← match h.proof with
    | .inl n => mkConstWithFreshMVarLevels n
    | .inr t => pure t
  let (bs, _, target) ← forallMetaTelescope (← instantiateMVars (← inferType p))
  let .app _ r ← unpack target | failure
  let shift := h.kind == ``Shiftable
  let r := if shift then mkApp r k else r
  let .forallE _ t _ _ ← whnf (← inferType r) | failure
  let ps ← withLocalDeclD `z t fun z => do paths z (← normalize (mkApp r z))
  let a ← tuple t ps
  let b ← normalize (mkApp r a) (project := true)
  guard (b.getAppNumArgs == e.getAppNumArgs)
  withReducible do
    guard (← isDefEq b.getAppFn e.getAppFn)
    for (u, v) in b.getAppArgs.zip e.getAppArgs do guard (← isDefEq u v)
  let a ← instantiateMVars a
  let pr ← instantiateMVars (mkAppN p bs)
  guard (!a.hasExprMVar && !pr.hasExprMVar && !mentions pr x)
  if shift then guard (!mentions pr k)
  return (pr, a)

private def once (e : Expr) : MetaM Expr := do
  let e' ← whnfCore e
  if e' != e then return e'
  let some u ← unfoldDefinition? e | failure
  return u

/-- Terms often have pointwise dependence on x as required, but with the evaluation
`@x i` hidden behind definitions (e.g. `@f x i` where `f` works pointwise). Try to
expose it by selective unfolding. Seek a subterm that still uses x other than at i,
also mentions i, and is as small as possible to avoid unfolding e.g. the outer norm. -/
private def expose (x i e : Expr) : MetaM Expr := do
  let bad (b : Expr) :=
    mentions b i && mentions b x &&
      mentions (replace b (mkApp x i) i) x
  let step : StateT Bool MetaM Expr := Meta.transform e
    (pre := fun b => do
      if (← get) || !bad b then return .done b else return .continue)
    (post := fun b => do
      if ← get then return .done b
      set true
      return .done (← once b))
  let (e', true) ← step.run false | failure
  guard (e' != e)
  return e'

/-- Express the family `t` (depending on fvars k : ℕ, x : Hy α) as a fixed function
mapped over x. -/
private def extract (k α x t : Expr) : MetaM Expr :=
  withLocalDeclD `a α fun a =>
    withLocalDeclD `i (mkConst ``UIdx) fun i => do
      let c := replace (t.beta #[i]) (mkApp x i) a
      for v in [i, k, x] do
        if mentions c v then failure
      let f ← mkLambdaFVars #[a] c
      check f
      return f

/-- Expose logical structure and pick a rule. In shift mode k is a fresh fvar; in
local mode it's a parameter. For recursive predicate subgoals produced by `step`,
β alone should suffice for renormalization: they arise from logical rules applied
after normalization. -/
private partial def predicate (hs : Array Hint) (shift : Bool) (k α x b : Expr) (betaOnly := false) :
    MetaM (Expr × Expr) :=
  withIncRecDepth do
    let b ← if betaOnly then Core.betaReduce b else normalize b
    let use (L S : Name) : MetaM (Expr × Expr) :=
      do return (b, ← mkConstWithFreshMVarLevels (if shift then S else L))
    if !mentions b x then
      let const ← if shift then pure (!mentions b k) else pure true
      if const then return ← use ``Local.const ``Shiftable.const
    let kind := if shift then ``Shiftable else ``Local
    for h in hs do
      if h.keyMatches kind b.getAppFn then
        if let some (pr, a) ← observing? (h.matchApp k x b) then
          if shift then
            return (b, ← mkAppM ``Shiftable.comp #[pr, ← extract k α x (← normalize a)])
          return (b, ← mkAppM ``pred #[pr, k, α, ← mkLambdaFVars #[x] a])
    if b.isForall then
      if ← isProp b.bindingDomain! then return ← use ``Local.imp ``Shiftable.imp
      return ← use ``Local.all ``Shiftable.all
    let atom (L S : Name) : MetaM (Expr × Expr) := do
      if !shift then return ← use L S
      let .app _ t := b | failure
      return (b, ← mkAppM S #[← extract k α x t])
    match b.getAppFn.constName? with
    | some ``Ev => atom ``ev_comp ``Shiftable.ev
    | some ``Std => atom ``std_comp ``Shiftable.std_comp
    | some ``And => use ``Local.and ``Shiftable.and
    | some ``Or => use ``Local.or ``Shiftable.or
    | some ``Not => use ``Local.not ``Shiftable.not
    | some ``Iff => use ``Local.iff ``Shiftable.iff
    | some ``Exists => use ``Local.ex ``Shiftable.ex
    | _ => predicate hs shift k α x (← once b)

/-- Candidate subterms `@t i`, with t depending on x but not i. -/
private def candidates (x i body : Expr) : MetaM (Array Expr) := do
  let (_, es) ← (body.forEachWhere (fun e =>
    e.isApp && e.appArg! == i && e.appFn! != x && !e.hasLooseBVars &&
    mentions e x && !mentions e.appFn! i)
    (fun e => modify (·.push e)) : StateT (Array Expr) MetaM Unit).run #[]
  return es

/-- Prove locality by pointwise dependence, by a direct hint or by factoring
through a function covered by a hint. `x` is the local argument. -/
private def functionRule (hs : Array Hint) (k α x i body : Expr) : MetaM Expr := do
  let mut b := body
  for _ in [:64] do
    let e ← normalize b
    -- First try the easy case: pointwise dependence.
    if let some u ← withLocalDeclD `a (mkApp α i) fun a => do
        let c := replace e (mkApp x i) a
        if mentions c x then return none
        return some (← mkLambdaFVars #[i, a] c) then
      check u
      return ← mkAppM ``pointwise #[k, u]
    for app in ← candidates x i e do
      let f := app.appFn!
      for h in hs do
        if h.keyMatches ``LocalFun f.getAppFn then
          if let some (pr, a) ← observing? (h.matchApp k x f) then
            guard (!mentions pr i && !mentions a i)
            if e == app then
              return ← mkAppM ``func #[pr, k, α, ← mkLambdaFVars #[x] a]
            -- Through f, and recurse after replacing this subexpression with a new input.
            let s ← mkLambdaFVars #[x] f
            let t ← withLocalDeclD `y (← inferType f) fun y =>
              mkLambdaFVars #[x, y, i] (replace e app (mkApp y i))
            check t
            return ← mkAppM ``factor #[k, s, t]
    b ← expose x i e
  failure

private def step (hs : Array Hint) (child : Bool) (m : MVarId) : MetaM (List MVarId) :=
  m.withContext do
    let t₀ ← instantiateMVars (← m.getType)
    guard (!t₀.hasExprMVar)
    let t ← unpack t₀
    let (field, rule) ← match t.getAppFnArgs with
    | (``Shiftable, #[α, p]) =>
      withLocalDeclD `k (mkConst ``Nat) fun k => do
        withLocalDeclD `x (← mkAppM ``Hy #[α]) fun x => do
          let (body, rule) ← predicate hs true k α x (mkApp2 p k x) child
          return (← mkLambdaFVars #[k, x] body, rule)
    | (``Local, #[α, k, p]) =>
      withLocalDeclD `x (← mkAppM ``Family #[α]) fun x => do
        let (body, rule) ← predicate hs false k α x (mkApp p x) child
        return (← mkLambdaFVars #[x] body, rule)
    | (``LocalFun, #[α, _, k, f]) =>
      withLocalDeclD `x (← mkAppM ``Family #[α]) fun x =>
        withLocalDecl `i .instImplicit (mkConst ``UIdx) fun i => do
          return (f, ← functionRule hs k α x i (mkApp2 f x i))
    | _ => failure
    let target := mkApp t.appFn! field
    let m ← if target == t₀ then pure m else m.change target
    -- During recursion, apply only terms without holes: the next goals should come
    -- from applying the rule, not from the hints themselves.
    let rule ← instantiateMVars rule
    guard (!rule.hasExprMVar)
    check rule
    m.apply rule

private partial def solve (hs : Array Hint) (child : Bool) (m : MVarId) : MetaM (List MVarId) :=
  withIncRecDepth do
    if ← m.isAssigned then return []
    if let some ms ← observing? (step hs child m) then
      return (← ms.mapM (solve hs true)).flatten
    let t ← instantiateMVars (← m.getType)
    if t.hasExprMVar then return [m]
    if t.isAppOf ``LE.le then
      if let some ms ← observing? (m.applyConst ``le_refl) then return ms
    return [← m.change (← Core.betaReduce t)]

/-- Recursively establish locality (`Local`/`LocalFun`, also the `₂` versions).
This unfolds predicates to see logical connectives, quantifiers over families, `Ev`
and `Std`. The types quantified over can be `Family α` (or `Hy`), but must not depend
on preceding variables. Works syntactically; for instance the term inside `Ev`
(after beta/eta/zeta) should use the index implicitly in the usual way, accessing the family
only at the current index. Can sometimes handle terms that are pointwise but require
some additional unfolding to see this (tries to selectively unfold an expression
involving both the index and problematic uses of the family).

**Hints.** Besides unfolding, can also use given proofs of locality. Provide terms
as in `show_local [h₁, ..., hₙ]` or register lemmas via `@[local_rule]`.
Useful for opaque predicates/functions; also *strongly recommended* to limit
formula size even when unfolding is available.

* Given a proof of `Local k P` (with `P` headed by a constant or free variable),
  the tactic can handle applications `P t` by proving the locality of `t` as
  function of the local argument; similarly for `Local₂`.
* Can have parameters (must be inferable from the application); can also use
  higher-arity patterns like
  `Local k (fun z : Hy (α × β × γ) => R z.1 z.2.1 z.2.2)`.
  Use the indicated form (head syntactically visible; coordinates of the tuple
  obtained using the standard projections and passed on as whole families). Avoid
  overlapping rules. The first match is used; parameters and tuple entries are
  inferred by matching arguments using reducible transparency.
* Also works with functions (`LocalFun` etc); matchable occurrences inside
  e.g. `Ev` should be syntactically visible (after beta/eta/zeta), evaluated
  at the implicit index, with arguments not depending on that index or on
  more deeply bound variables.

May leave unsolved subgoals, e.g. for more complex expressions and level inequalities.
Use with goals and hints without metavariables.
-/
scoped syntax "show_local" (" [" term,* "]")? : tactic

/-- Recursively establish `Shiftable` or `Shiftable₂`. Unfolds definitions at
the head of a predicate to see logical connectives, quantifiers over fixed
`Hy` types, `Ev` and `Std` of countable types like ℕ. Within those atoms, terms
(after beta/eta/zeta) should be pointwise and independent of the level and index,
apart from dependence through the input and quantified variables.

`show_shiftable [h₁, ...]` can use given proofs `h₁ : Shiftable P` etc as
hints. Also `@[local_rule]` (same pattern format as in `show_local`).
Use with goals and hints without
metavariables. May leave subgoals.
-/
scoped syntax "show_shiftable" (" [" term,* "]")? : tactic

private def run (hs : Array Term) : TacticM Unit := withMainContext do
  let hs ← hints hs
  liftMetaTactic (solve hs false)

elab_rules : tactic
| `(tactic| show_local $[[$hs,*]]?) => run ((hs.map (·.getElems)).getD #[])

elab_rules : tactic
| `(tactic| show_shiftable $[[$hs,*]]?) => run ((hs.map (·.getElems)).getD #[])

end LocalTactic
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

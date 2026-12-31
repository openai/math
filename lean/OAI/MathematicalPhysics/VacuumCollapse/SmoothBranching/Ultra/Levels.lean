module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Base

/-!
# Levels of standardness

`Std k x` says `x` only depends (modulo equality in the ultrapower) on the first
`k` draws of the ultrapower index. Level zero is ordinary standardness. Each
level contains a natural number larger than all naturals of the preceding level.

`Std k` values are closed under application and standard functions; in particular
witnesses for internal existentials with `Std k` parameters can be taken `Std k`.
Also, an internal predicate has a `Std k` trace on `Std k` values; this uses
disintegration.

`Std k` is not internal. One mustn't assume e.g. induction on `Std k` naturals
for arbitrary predicates.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

section

open Filter Frame

theorem ev_given (k : ℕ) {p : Hy Prop} :
    Ev ({j | @p j} ∈ given k inferInstance) ↔ Ev p := by
  change {j | @p j} ∈ ultra.bind (given k) ↔ {j | @p j} ∈ ultra
  rw [ultra_bind]

/-- Level-`k` standardness: equality (mod `Ev`) to a fiberwise constant. -/
def Std {α : Type*} (k : ℕ) (x : Hy α) : Prop :=
  ∃ y : Hy α, Ev (x = y) ∧ ∀ i j, j ∈ fiber k i → @y j = @y i

variable {α β γ : Type*} {k l : ℕ} {x x' : Hy α} {y : Hy β}

theorem std_iff :
    Std k x ↔ ∃ y : Hy α, Ev (x = y) ∧ ∀ i j, j ∈ fiber k i → @y j = @y i := .rfl

theorem Std.of_fiber (h : ∀ i j, j ∈ fiber k i → @x j = @x i) : Std k x :=
  ⟨x, .of_forall rfl, h⟩

theorem Std.const (a : α) : Std k a := .of_fiber fun _ _ _ => rfl

theorem Std.congr (hx : Std k x) (heq : Ev (x = x')) : Std k x' := by
  obtain ⟨x, h, hx⟩ := hx
  exact ⟨x, (heq.and h).mono (fun h => h.1.symm.trans h.2), hx⟩

theorem Std.mono (hx : Std k x) (hle : k ≤ l) : Std l x :=
  hx.imp fun _ h => ⟨h.1, fun _ _ hji => h.2 _ _ (fiber_mono hle hji)⟩

theorem std_zero_iff : Std 0 x ↔ ∃ a : α, Ev (x = a) := by
  constructor
  · rintro ⟨x₀, h, hx⟩
    exact ⟨@x₀ ⟨0⟩, h.mono fun [j : UIdx] e => e.trans (hx ⟨0⟩ j (by rw [fiber_zero]; trivial))⟩
  · rintro ⟨a, h⟩
    exact ⟨a, h, fun _ _ _ => rfl⟩

theorem Std.app {f : Hy (α → β)} (hf : Std k f) (hx : Std k x) : Std k (f x) := by
  obtain ⟨f₀, he, hf⟩ := hf
  obtain ⟨x₀, he', hx⟩ := hx
  exact ⟨f₀ x₀, (he.and he').mono (fun h => _root_.congr h.1 h.2),
    fun _ _ h => _root_.congr (hf _ _ h) (hx _ _ h)⟩

theorem Std.map (hx : Std k x) (f : α → β) : Std k (f x) := (Std.const f).app hx

theorem Std.map₂ (hx : Std k x) (hy : Std k y) (f : α → β → γ) :
    Std k (f x y) := (hx.map f).app hy

variable {p : Hy (α → Prop)}

theorem Std.ev_exists (hp : Std k p) :
    Ev (∃ x, p x) ↔ ∃ x : Hy α, Std k x ∧ Ev (p x) := by
  constructor
  · intro h
    obtain ⟨_, x, _⟩ := h.exists_point
    have : Nonempty α := ⟨x⟩
    exact ⟨Classical.epsilon p, hp.map _, h.mono Classical.epsilon_spec⟩
  · rintro ⟨x, _, hx⟩
    exact hx.mono fun h => ⟨x, h⟩

theorem Std.ev_forall (hp : Std k p) :
    Ev (∀ x, p x) ↔ ∀ x : Hy α, Std k x → Ev (p x) := by
  refine not_iff_not.mp ?_
  rw [← ev_not]
  simp only [not_forall]
  rw [(hp.map (fun p x => ¬p x)).ev_exists]
  simp only [ev_not, exists_prop]

theorem std_induction {p : Hy (ℕ → Prop)} (hp : Std k p)
    (h0 : Ev (p 0))
    (hs : ∀ n : Hy ℕ, Std k n → Ev (p n) → Ev (p (n + 1))) :
    Ev (∀ n, p n) := by
  have h : Ev (∀ n, p n → p (n + 1)) :=
    (hp.map (fun p n => p n → p (n + 1))).ev_forall.mpr fun n hn => ev_imp.mpr (hs n hn)
  filter_upwards [h0, h] with _ h0 h
  exact Nat.rec h0 h

theorem Std.given_eq (hx : Std k x) :
    Ev (∀ᶠ j in (given k inferInstance : Filter UIdx), @x j = x) := by
  obtain ⟨x₀, he, hx⟩ := hx
  have he' : Ev (∀ᶠ j in (given k inferInstance : Filter UIdx), @x j = @x₀ j) := (ev_given k).mpr he
  filter_upwards [he, he'] with i hei hei'
  filter_upwards [hei', fiber_mem_given k i] with j hej hji
  exact hej.trans ((hx i j hji).trans hei.symm)

/-- The level-`k` trace of an internal predicate. -/
noncomputable def condition (k : ℕ) (p : Hy (α → Prop)) : Hy (α → Prop) :=
  fun a => ∀ᶠ j in (given k inferInstance : Filter UIdx), @p j a

theorem std_condition : Std k (condition k p) :=
  .of_fiber fun _ _ h => funext fun _ => by simp [condition, given_eq_of_mem h]

theorem condition_iff (hx : Std k x) :
    Ev (condition k p x) ↔ Ev (p x) := by
  rw [← ev_given k (p := p x)]
  refine ev_iff.mp (hx.given_eq.mono fun [i : UIdx] hi => ?_)
  change (∀ᶠ j in (given k i : Filter UIdx), @p j (@x i)) ↔
    (∀ᶠ j in (given k i : Filter UIdx), @p j (@x j))
  exact eventually_congr (hi.mono fun _ h => by rw [h])

/-- Law of a value conditional on level k. -/
noncomputable def distAt (k : ℕ) (x : Hy α) : Hy (Ultrafilter α) :=
  (given k inferInstance).map @x

theorem std_distAt : Std k (distAt k x) :=
  .of_fiber fun _ _ h => by simp [distAt, given_eq_of_mem h]

theorem mem_distAt {s : Hy (Set α)} (hs : Std k s) :
    Ev (s ∈ distAt k x) ↔ Ev (x ∈ s) :=
  condition_iff (p := fun s => x ∈ s) hs

/-- Elements of a standard hyperfinite set are standard (all at level `k`). -/
theorem Std.of_mem_finite {s : Hy (Set α)} (hs : Std k s) (hf : Ev (Set.Finite s))
    (hx : Ev (x ∈ s)) : Std k x := by
  have hd := (mem_distAt hs).mpr hx
  have he : Ev (∃ a : α, distAt k x = pure a) := by
    filter_upwards [hf, hd] with _ hf hd
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hf hd
    exact ⟨a, ha⟩
  obtain ⟨a, ha, h⟩ := (std_distAt.map (fun d : Ultrafilter α => fun a => d = pure a)).ev_exists.mp he
  have hx' : Ev ({y | a = y} ∈ distAt k x) := by
    filter_upwards [h] with _ h
    rw [h]
    exact rfl
  exact ha.congr ((mem_distAt (ha.map (fun a => {y | a = y}))).mp hx')

variable {m n : Hy ℕ}

theorem Std.of_le (hm : Std k m) (h : Ev (n ≤ m)) : Std k n :=
  (hm.map (fun x => {y | y ≤ x})).of_mem_finite (.of_forall (Set.finite_le_nat _)) h

theorem not_std_iff : ¬ Std k n ↔ ∀ m : Hy ℕ, Std k m → Ev (m < n) := by
  constructor
  · intro hn m hm
    rw [← not_not (a := Ev (m < n)), ← ev_not]
    intro h
    exact hn (hm.of_le (h.mono not_lt.mp))
  · intro h hn
    obtain ⟨_, hi⟩ := (h n hn).exists_point
    exact lt_irrefl _ hi

/-- A natural beyond all level k naturals. -/
noncomputable def fresh (k : ℕ) : Hy ℕ := digit k inferInstance

theorem std_fresh (h : k < l) : Std l (fresh k) :=
  .of_fiber fun _ _ hf => hf k h

theorem not_std_fresh : ¬ Std k (fresh k) := by
  refine not_std_iff.mpr fun n hn => (mem_distAt (hn.map (fun n => {m | n < m}))).mp ?_
  filter_upwards [given_map_digit k] with i hi
  change {m | @n i < m} ∈ (given k i).map (digit k)
  rw [hi]
  exact Nat.hyperfilter_le_atTop (eventually_gt_atTop _)

/-- Overspill. The witness can even be taken standard at level one higher. -/
theorem std_overspill (p : Hy (ℕ → Prop)) (h : ∀ n : Hy ℕ, Std k n → Ev (p n)) :
    ∃ n : Hy ℕ, Std (k + 1) n ∧ ¬ Std k n ∧ Ev (p n) := by
  classical
  let n : Hy ℕ := Nat.findGreatest p (fresh k)
  refine ⟨n, (std_fresh (Nat.lt_succ_self k)).of_le (.of_forall (Nat.findGreatest_le _)),
    not_std_iff.mpr (fun m hm => ?_), ?_⟩
  · filter_upwards [not_std_iff.mp not_std_fresh m hm, h (m + 1) (hm.map Nat.succ)] with _ h1 h2
    exact Nat.le_findGreatest h1 h2
  · exact (h 0 (.const _)).mono (fun h => Nat.findGreatest_spec (Nat.zero_le _) h)

/-- Relative countable saturation for an internal sequence of tests. -/
theorem std_sat (p : Hy (ℕ → α → Prop))
    (h : ∀ n : Hy ℕ, Std k n → Ev (∃ a, ∀ m ≤ n, p m a)) :
    ∃ a : Hy α, ∀ m : Hy ℕ, Std k m → Ev (p m a) := by
  obtain ⟨n, _, hn, h⟩ := std_overspill (fun n => ∃ a, ∀ m ≤ n, p m a) h
  obtain ⟨a, ha⟩ := ev_exists.mp h
  exact ⟨a, fun m hm => ev_imp.mp (ha.all m) ((not_std_iff.mp hn m hm).mono le_of_lt)⟩

theorem std_uniformize (p : Hy (ℕ → α → Prop))
    (mono : Ev (∀ a, Monotone fun n => p n a))
    (h : ∀ a : Hy α, ∃ n : Hy ℕ, Std k n ∧ Ev (p n a)) :
    ∃ n : Hy ℕ, Std k n ∧ Ev (∀ a, p n a) := by
  by_contra h'
  obtain ⟨n, _, hn, hbad⟩ := std_overspill (k := k) (p := fun n => ¬∀ a, p n a)
    (fun n hn => ev_not.mpr (fun h => h' ⟨n, hn, h⟩))
  simp only [not_forall] at hbad
  obtain ⟨a, ha⟩ := ev_exists.mp hbad
  obtain ⟨m, hm, h⟩ := h a
  apply ev_not.mp ha
  filter_upwards [mono, not_std_iff.mp hn m hm, h] with _ hm hmn h using hm a hmn.le h

end

open Lean Meta Elab Tactic

private meta def splitStd (t : Expr) : MetaM (Expr × Expr × Expr) := do
  let t := (← instantiateMVars t).headBeta
  if t.hasExprMVar then throwError "type contains metavariables"
  unless t.isAppOfArity ``SmoothBranching.Ultra.Std 3 do throwError "expected Std, got {t}"
  return (t.getArg! 0, t.getArg! 1, t.getArg! 2)

/-- Prove `Std k` of an internal expression constructed from other `Std k` values.
Supply the proofs of standardness of its components as in `ustd [hx, hy]`; they will be
abstracted in order (like rewriting). -/
scoped elab "ustd" " [" hs:term,* "]" : tactic => closeMainGoalUsing `ustd fun t _ => do
  let (_, k, x) ← splitStd t
  let hs ← hs.getElems.mapM fun h => do
    let u ← mkFreshLevelMVar
    let α ← mkFreshExprMVar (mkSort (.succ u))
    let y ← mkFreshExprMVar (mkApp (.const ``Hy [.succ u]) α)
    elabTermEnsuringType h <| mkApp3 (.const ``Std [u]) α k y
  -- Abstract, within the expression for x, the values whose standardness we know;
  -- the resulting function should no longer refer to the index.
  let f ← withLocalDeclD `i (.const ``UIdx []) fun i => do
    let mut f ← Core.betaReduce (.app x i)
    for h in hs do
      let (α, _, y) ← splitStd (← inferType h)
      let p ← Core.betaReduce (.app y i)
      let body ← withImplicit <| kabstract f p
      f := .lam `v α body .default
      Meta.check f
    if f.containsFVar i.fvarId! then throwError "expression still depends on index: {f}"
    return f
  let mut pf ← mkAppOptM ``Std.const #[none, some k, some f]
  for h in hs.reverse do pf ← mkAppM ``Std.app #[pf, h]
  unless ← isDefEq (← inferType pf) t do throwError "abstraction type mismatch"
  return pf

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

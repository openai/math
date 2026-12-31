module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Bus

/-!
# Scheduling

The iterations of the ADS exterior have delicate scheduling requirements.
For example, the complexity increases arbitrarily slowly compared to frequency;
and several cutoffs or costs may only become known after fixing the slots.
We also have to synchronize different runs and maintain internal invariants.

This file gives generic scheduling and compactness lemmas and implements
the choice of `Play`. See `Desk` and `Bus` for schedules and their use,
especially `Desk.Late`, `Promise`, `Reserve` and `Agenda`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Scheduler

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

section
open Filter Relation Ultra ZoomCalc Stage

/-! ## Slowly walking to infinity -/

section
variable {α : Type} (R : α → α → Prop)

/-- Can reach target in given number of steps. -/
private def Reach (p : α → Prop) : ℕ → α → Prop
  | 0, a => p a
  | n+1, a => ∃ b, R a b ∧ Reach p n b

private theorem reach_of_path (p : α → Prop) {a b : α}
    (h : ReflTransGen R a b) (hp : p b) : ∃ n, Reach R p n a := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hp⟩
  | head h _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, _, h, hn⟩

private structure Goal (p : ℕ → α → Prop) where
  x : α
  index : ℕ
  wait : ℕ
  ready : Reach R (p index) wait x

/-- Visit a countable list of goals, given finite accessibility of each one. -/
private theorem chase (refl : ∀ a, R a a) (p : ℕ → α → Prop)
    (h : ∀ k a, ∃ b, ReflTransGen R a b ∧ p k b) (x : α) :
    ∃ f : ℕ → α, f 0 = x ∧ (∀ i, R (f i) (f (i+1))) ∧ ∀ k, ∃ i, p k (f i) := by
  classical
  have can k a : ∃ n, Reach R (p k) n a :=
    let ⟨_, e, t⟩ := h k a; reach_of_path R _ e t
  have step (a : Goal R p) : ∃ b : Goal R p, R a.x b.x ∧
      ((b.index = a.index ∧ b.wait < a.wait) ∨
       (b.index = a.index + 1 ∧ p a.index a.x)) := by
    rcases a with ⟨a, k, _|n, hr⟩
    · obtain ⟨n, hn⟩ := can (k+1) a
      exact ⟨⟨a, k+1, n, hn⟩, refl _, .inr ⟨rfl, hr⟩⟩
    · rw [Reach] at hr
      obtain ⟨b, r, hb⟩ := hr
      exact ⟨⟨b, k, n, hb⟩, r, .inl ⟨rfl, Nat.lt_succ_self _⟩⟩
  obtain ⟨n, hn⟩ := can 0 x
  choose next hs using step
  let g : ℕ → Goal R p := Nat.rec ⟨x, 0, n, hn⟩ (fun _ => next)
  have visit (k : ℕ) (hk : ∃ i, (g i).index = k) :
      (∃ i, (g i).index = k+1) ∧ ∃ i, p k (g i).x := by
    obtain ⟨i, hi, hi'⟩ :=
      (measure fun i => (g i).wait).wf.has_min {i | (g i).index = k} hk
    change (g i).index = k at hi
    subst k
    rcases (hs (g i)).2 with ⟨e, lt⟩ | ⟨e, done⟩
    · exact (hi' (i+1) e lt).elim
    · exact ⟨⟨i+1, e⟩, i, done⟩
  have all (k : ℕ) : ∃ i, (g i).index = k := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih => exact (visit k ih).1
  exact ⟨fun i => (g i).x, rfl, fun i => (hs (g i)).1, fun k => (visit k (all k)).2⟩

private theorem stutter (d : ℕ → ℕ) (hd : d 0 = 0) :
    ∃ g : ℕ → ℕ, g 0 = 0 ∧
      (∀ i, g (i+1) = g i ∨ g (i+1) = g i+1) ∧
      (∀ i, d (g i) ≤ i) ∧ Function.Surjective g := by
  let g : ℕ → ℕ := Nat.rec 0 (fun i k => if d (k+1) ≤ i+1 then k+1 else k)
  have eqn (i : ℕ) : g (i+1) = if d (g i+1) ≤ i+1 then g i+1 else g i := rfl
  have rise (i : ℕ) : g (i+1) = g i ∨ g (i+1) = g i+1 := by
    rw [eqn]; split
    · right; rfl
    · left; rfl
  refine ⟨g, rfl, rise, fun i => ?_, fun k => ?_⟩
  · induction i with
    | zero => exact hd.le
    | succ i ih =>
      rw [eqn]; split
      · assumption
      · exact ih.trans (Nat.le_succ _)
  · induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨i, hi⟩ := ih
      by_contra! h
      have stale (n : ℕ) : g (i+n) = k := by
        induction n with
        | zero => exact hi
        | succ n ih =>
          rcases rise (i+n) with l|l
          · exact l.trans ih
          · exact (h (i+n+1) (l.trans (congrArg (· + 1) ih))).elim
      apply h (i + d (k+1) + 1)
      rw [eqn, stale, ite_eq_left (by omega)]

private theorem walk (refl : ∀ a, R a a) (p : ℕ → α → Prop)
    (h : ∀ k a, ∃ b, ReflTransGen R a b ∧ p k b)
    (x : α) (delay : α → ℕ) (hx : delay x = 0) :
    ∃ f : ℤ → α, (∀ i, i ≤ 0 → f i = x) ∧
      (∀ i, R (f i) (f (i+1))) ∧
      (∀ i, 0 ≤ i → delay (f i) ≤ i) ∧ ∀ k, ∃ i, p k (f i) := by
  obtain ⟨u, uz, ur, up⟩ := chase R refl p h x
  obtain ⟨g, gz, gr, gi, gs⟩ := stutter (fun n => delay (u n)) (by rw [uz]; exact hx)
  refine ⟨fun i => u (g i.toNat), ?_, ?_, ?_, ?_⟩ <;> dsimp only
  · intro i hi
    rw [Int.toNat_of_nonpos hi, gz, uz]
  · intro i
    rcases le_or_gt (i+1) 0 with hi | hi
    · rw [Int.toNat_of_nonpos hi, Int.toNat_of_nonpos (show i ≤ 0 by omega)]
      exact refl _
    · rw [show (i+1).toNat = i.toNat+1 by omega]
      rcases gr i.toNat with e|e
      · rw [e]; exact refl _
      · rw [e]; exact ur _
  · intro i hi; have := gi i.toNat; omega
  · intro k
    obtain ⟨n, hn⟩ := up k
    obtain ⟨m, rfl⟩ := gs n
    exact ⟨m, by rw [Int.toNat_natCast]; exact hn⟩

end

variable [Request] [Design] [Forecast]

private structure Card (N : Menu → ℕ) where
  menu : Menu
  ready : ℕ
  enough : N menu ≤ ready

namespace Card
variable {N : Menu → ℕ}

private structure Next (a b : Card N) : Prop where
  pages : a.menu.Next b.menu
  le : a.ready ≤ b.ready
  small : b.ready ≤ a.ready + 1

private theorem refl (a : Card N) : Next a a :=
  ⟨.refl _, le_rfl, Nat.le_succ _⟩

/-- Raise readiness to any goal. -/
private theorem raise (a : Card N) (k : ℕ) :
    ∃ b, ReflTransGen Next a b ∧ b.menu = a.menu ∧ k ≤ b.ready := by
  induction k with
  | zero => exact ⟨a, .refl, rfl, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨b, hb, e, le⟩ := ih
    exact ⟨⟨b.menu, b.ready+1, b.enough.trans (Nat.le_succ _)⟩,
      .tail hb ⟨.refl _, Nat.le_succ _, le_rfl⟩, e, Nat.succ_le_succ le⟩

private theorem follow (a : Card N) {m : Menu}
    (path : ReflTransGen Menu.Next a.menu m) :
    ∃ b, ReflTransGen Next a b ∧ b.menu = m := by
  induction path with
  | refl => exact ⟨a, .refl, rfl⟩
  | @tail m n _ mn ih =>
    obtain ⟨b, hb, e⟩ := ih
    obtain ⟨c, hc, e', le⟩ := raise b (N n)
    rw [← e, ← e'] at mn
    exact ⟨⟨n, c.ready, le⟩, .tail (.trans hb hc) ⟨mn, le_rfl, Nat.le_succ _⟩, rfl⟩

private theorem path_high (k : ℕ) (a : Card N) :
    ∃ b, ReflTransGen Next a b ∧ k ≤ b.ready ∧ ∀ q, Menu.Fine q → k ≤ b.menu.v q := by
  obtain ⟨m, path, high⟩ := a.menu.path_high k
  obtain ⟨b, hb, e⟩ := follow a path
  obtain ⟨c, hc, e', le⟩ := raise b k
  rw [← e, ← e'] at high
  exact ⟨c, .trans hb hc, le, high⟩

end Card

/-- Choose a schedule. We may require any readiness threshold depending
on menu, and lower index bounds depending on both menu and readiness.
We just have to meet these requests at the specified initial pair. -/
theorem schedule (initial : Menu) (threshold : Menu → ℕ)
    (r : ℕ) (hr : threshold initial ≤ r)
    (delay : Menu → ℕ → ℕ) (fit : delay initial r = 0) :
    ∃ s : Schedule, s.page 0 = initial ∧ s.ready 0 = r ∧
      (∀ i, threshold (s.page i) ≤ s.ready i) ∧
      ∀ i : ℤ, 0 ≤ i → delay (s.page i) (s.ready i) ≤ i := by
  classical
  let x : Card threshold := ⟨initial, r, hr⟩
  let p k (a : Card threshold) := k ≤ a.ready ∧ ∀ q, Menu.Fine q → k ≤ a.menu.v q
  let d (a : Card threshold) :=
    max (delay a.menu a.ready) (if a.menu = initial then 0 else a.ready+1)
  have z : d x = 0 := by simp [d, x, fit]
  obtain ⟨f, left, step, late, high⟩ := walk Card.Next Card.refl p Card.path_high x d z
  have mono : Monotone (fun i => (f i).ready) :=
    monotone_int_of_le_succ (fun i => (step i).le)
  let s : Schedule := {
    page i := (f i).menu
    next i := (step i).pages
    grow := by
      intro q hq
      apply Monotone.tendsto_atTop_atTop
      · exact monotone_int_of_le_succ (fun i => (step i).pages.le q)
      · exact fun k => let ⟨i, hi⟩ := high k; ⟨i, hi.2 q hq⟩
    ready i := (f i).ready
    ready_mono := mono
    ready_next i := (step i).small
    ready_grow := mono.tendsto_atTop_atTop (fun k => let ⟨i, hi⟩ := high k; ⟨i, hi.1⟩)
    ready_left i h := by rw [left i h, left 0 le_rfl]
    frozen i h := by
      rw [left 0 le_rfl]
      rcases le_total i 0 with hi | hi
      · rw [left i hi]
      · change (f i).menu = initial
        by_contra e
        have bound := late i hi
        dsimp only [d] at bound
        rw [ite_eq_right e] at bound
        omega
  }
  refine ⟨s, congrArg Card.menu (left 0 le_rfl), congrArg Card.ready (left 0 le_rfl),
    fun i => (f i).enough, fun i hi => ?_⟩
  exact le_trans (Int.ofNat_le.mpr (le_max_left ..)) (late i hi)

theorem schedule_with (initial : Menu) (threshold : Menu → ℕ)
    (r : ℕ) (hr : threshold initial ≤ r)
    (P : Menu → ℕ → ℤ → Prop) (fit : ∀ i, 0 ≤ i → P initial r i)
    (possible : ∀ m n, ∀ᶠ i in atTop, P m n i) :
    ∃ s : Schedule, s.page 0 = initial ∧ s.ready 0 = r ∧
      (∀ i, threshold (s.page i) ≤ s.ready i) ∧
      ∀ i : ℤ, 0 ≤ i → P (s.page i) (s.ready i) i := by
  have h m n : ∃ d : ℕ, (m = initial ∧ n = r → d = 0) ∧ ∀ i : ℤ, d ≤ i → P m n i := by
    by_cases e : m = initial ∧ n = r
    · rw [e.1, e.2]
      exact ⟨0, fun _ => rfl, fit⟩
    · obtain ⟨j, hj⟩ := eventually_atTop.mp (possible m n)
      exact ⟨j.toNat, fun h => (e h).elim, fun i hi => hj i (by omega)⟩
  choose d hd using h
  obtain ⟨s, hp, hr', ht, late⟩ := schedule initial threshold r hr d ((hd _ _).1 ⟨rfl, rfl⟩)
  exact ⟨s, hp, hr', ht, fun i hi => (hd _ _).2 i (late i hi)⟩

/-- Any frequency cost is affordable by waiting, uniformly in schedule. -/
theorem can_afford (cost : ℝ) {start : ℝ} (hx : 1 < start) :
    ∀ᶠ i in atTop, ∀ a : Album, a.start = start → cost ≤ a.X i := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt cost hx
  filter_upwards [eventually_ge_atTop (n : ℤ)] with i hi a ha
  subst start
  exact hn.le.trans ((pow_le_pow_right₀ hx.le (Nat.le_succ n)).trans (a.start_pow_le_X hi))

theorem le_of_fit {cost start : ℝ} (fit : cost ≤ start)
    {i : ℤ} (hi : 0 ≤ i) (a : Album) (ha : a.start = start) :
    cost ≤ a.X i := by
  rw [← ha, ← a.X_zero] at fit
  exact fit.trans (a.X_strictMono.monotone hi)

/-- Plan an infinite run with given initial data and costs. -/
theorem plan (initial : Menu) (threshold : Menu → ℕ)
    (r : ℕ) (hr : threshold initial ≤ r)
    (speed : Menu → ℕ) (hs : ∀ m, 1 < speed m)
    (start : ℝ) (hx : 1 < start)
    (cost : Menu → ℕ → ℝ)
    (fit : cost initial r ≤ start) :
    ∃ a : Album, a.sched.page 0 = initial ∧ a.sched.ready 0 = r ∧
      a.speed = speed ∧ a.start = start ∧
      ∀ i : ℤ, 0 ≤ i →
        threshold (a.sched.page i) ≤ a.sched.ready i ∧
        cost (a.sched.page i) (a.sched.ready i) ≤ a.X i := by
  obtain ⟨s, hp, hr', ht, hc⟩ := schedule_with initial threshold r hr
    (fun m n i => ∀ a : Album, a.start = start → cost m n ≤ a.X i)
    (fun _ hi => le_of_fit fit hi) (fun _ _ => can_afford _ hx)
  let a : Album := ⟨s, speed, hs, start, hx⟩
  exact ⟨a, hp, hr', rfl, rfl, fun i hi => ⟨ht i, hc i hi a rfl⟩⟩

/-! ## Compactness for step conditions -/

private theorem threshold_aux (speed : Menu → ℕ) (P : Mark → Prop) (late : Prop)
    (h : ∀ [Zoom] [Desk], Desk.speedFn = speed → (late → Desk.Late) → Ev (P Desk.here)) :
    ∃ N : Menu → ℕ, ∀ z : Mark, z.book.speed = speed →
      N z.page ≤ z.ready → (N z.page : ℝ) ≤ z.X → (late → N z.page ≤ z.i) → P z := by
  suffices ∀ m, ∃ n : ℕ, ∀ z : Mark, z.page = m → z.book.speed = speed →
      n ≤ z.ready → (n : ℝ) ≤ z.X → (late → n ≤ z.i) → P z by
    choose N hN using this
    exact ⟨N, fun z => hN _ z rfl⟩
  intro m
  by_contra! hh
  choose z page hz hr hx hi bad using hh
  let w : Hy Mark := z (fresh 0)
  have large (n : ℕ) : Ev (n ≤ fresh 0) :=
    (huge_fresh.const_lt (n : ℝ)).mono fun h => Nat.cast_le.mp h.le
  have huge : Huge 0 w.X := huge_fresh.mono (.of_forall (hx _))
  have rich (n : ℕ) : Ev (n ≤ w.ready) := (large n).mono fun hn => hn.trans (hr _)
  let := Mark.zoomX w huge
  let := Desk.of w rich (.of_forall (hz _)) (.of_forall (page _)) one_pos
    (Mark.zoomX_eq w huge)
  have lt (hl : late) : Desk.Late := by
    intro k
    exact (large k.toNat).mono fun h => le_trans (by omega) (hi _ hl)
  obtain ⟨u, hu⟩ := (h rfl lt).exists_point
  exact bad (@fresh 0 u) hu

/-- Transfer a step condition. It suffices to prove it at desks
(fixed speed function); for a given menu we get a standard threshold on
readiness and frequency. The condition itself can quantify over
world indices, data and any other hypotheses. -/
theorem threshold (speed : Menu → ℕ) (P : Mark → Prop)
    (h : ∀ [Zoom] [Desk], Desk.speedFn = speed → Ev (P Desk.here)) :
    ∃ N : Menu → ℕ, ∀ z : Mark, z.book.speed = speed →
      N z.page ≤ z.ready → (N z.page : ℝ) ≤ z.X → P z := by
  obtain ⟨N, hN⟩ := threshold_aux speed P False (fun e _ => h e)
  exact ⟨N, fun z e r x => hN z e r x False.elim⟩

/-- With an index threshold, only need the proof at late desks. -/
theorem threshold_late (speed : Menu → ℕ) (P : Mark → Prop)
    (h : ∀ [Zoom] [Desk], Desk.speedFn = speed → Desk.Late → Ev (P Desk.here)) :
    ∃ N : Menu → ℕ, ∀ z : Mark, z.book.speed = speed →
      N z.page ≤ z.ready → (N z.page : ℝ) ≤ z.X → N z.page ≤ z.i → P z := by
  obtain ⟨N, hN⟩ := threshold_aux speed P True (fun e l => h e (l trivial))
  exact ⟨N, fun z e r x i => hN z e r x (fun _ => i)⟩

/-! ## Compact iteration

We apply `threshold_late` to all the promises, obtaining a threshold `N`.
We can afford the promised threshold on readiness and frequency in
every lane, beginning even at index zero. For the index threshold itself,
one fixed cutoff (`N firstMenu`) suffices thanks to `frozen`.

In addition there are the reserve costs to pay. These may depend on
the world index. We can afford them at startup for every fixed readiness,
hence for some unlimited readiness. After that we can continue arbitrarily
slowly, using schedules that may depend on the world.

This gives all the guarantees on the one synchronized schedule.
-/

variable [Block]

omit [Forecast] in
theorem start_huge (l : Lane) : Huge 0 l.start :=
  (Zoom.huge.rpow (.const (- -l.startWt))
    (.of_forall (by rw [neg_neg]; exact l.startWt_pos))).mono
    (.of_forall (Lane.start_eq l).ge)

section
variable (N : Menu → ℕ) (rs : List Reserve)

/-- All the frequency costs to pay. -/
private def Paid [UIdx] (m : Menu) (n : ℕ) (i : ℤ) : Prop :=
  ∀ l : Lane,
    (∀ a : Album, a.start = l.start → (N m : ℝ) ≤ a.X i) ∧
    ∀ r ∈ rs, ∀ k ≤ n, ∀ a : Album, a.start = l.start → r.bound l m k ≤ a.X i

private theorem paid_eventually [UIdx] (m : Menu) (n : ℕ) :
    ∀ᶠ i in atTop, Paid N rs m n i := by
  unfold Paid
  refine eventually_all.mpr fun l => eventually_and.mpr ⟨can_afford _ l.one_lt_start, ?_⟩
  exact (eventually_all_finite rs.finite_toSet).mpr fun _ _ =>
    (eventually_all_finite (Set.finite_Iic n)).mpr fun _ _ =>
      can_afford _ l.one_lt_start

private theorem paid_start (n : ℕ) :
    Ev (∀ i : ℤ, 0 ≤ i → Paid N rs firstMenu n i) := by
  have h : Ev (∀ l : Lane, (N firstMenu : ℝ) ≤ l.start ∧
      ∀ r ∈ rs, ∀ k ≤ n, r.bound l firstMenu k ≤ l.start) := by
    apply eventually_all.mpr
    intro l
    refine ev_and.mpr ⟨((start_huge l).const_lt _).mono fun h => h.le, ?_⟩
    exact (eventually_all_finite rs.finite_toSet).mpr fun r _ =>
      (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => r.startup l k
  filter_upwards [h] with _ h' i hi l
  exact ⟨le_of_fit (h' l).1 hi, fun r hr k hk => le_of_fit ((h' l).2 r hr k hk) hi⟩

private def Prepared [UIdx] (s : Schedule) : Prop :=
  (∀ i, N (s.page i) ≤ s.ready i) ∧
  ∀ i : ℤ, 0 ≤ i → Paid N rs (s.page i) (s.ready i) i

private theorem play_paid :
    ∃ _ : Play, Play.cutoff = N firstMenu ∧
      Ev (Prepared N rs Play.sched) := by
  let S := {s : Schedule // s.page 0 = firstMenu}
  let P : Hy (ℕ → S → Prop) := fun k s => k ≤ s.val.ready 0 ∧ Prepared N rs s.val
  have h (n : ℕ) : Ev (∃ s : S, ∀ k ≤ n, P k s) := by
    filter_upwards [paid_start N rs (max n (N firstMenu))] with u fit
    obtain ⟨s, hp, hr, ht, hc⟩ := schedule_with firstMenu N _ (le_max_right n _)
      (Paid N rs) fit (paid_eventually N rs)
    exact ⟨⟨s, hp⟩, fun k hk => ⟨le_trans (le_trans hk (le_max_left ..)) hr.ge, ht, hc⟩⟩
  obtain ⟨s, hs⟩ := sat P h
  exact ⟨⟨s.val, s.property, fun n => (hs n).mono fun h => h.1, N firstMenu⟩,
    rfl, (hs 0).mono fun h => h.2⟩

end

/-- Grant all scheduling requests, including a uniform tail cutoff. -/
theorem play (ps : List Promise) (rs : List Reserve) :
    ∃ _ : Play, (∀ p ∈ ps, p.Honored) ∧ ∀ r ∈ rs, r.Honored := by
  let P (z : Mark) := ∀ p ∈ ps, ∀ l, p.p l z
  have late : ∀ [Zoom] [Desk], Desk.speedFn = Menu.ratio → Desk.Late → Ev (P Desk.here) := by
    intro _ _ hs hl
    let : Desk.Compact := ⟨hs⟩
    exact (eventually_all_finite ps.finite_toSet).mpr fun p _ =>
      eventually_all.mpr fun l => p.stable l hl
  obtain ⟨N, hN⟩ := threshold_late Menu.ratio P late
  obtain ⟨s, hcut, good⟩ := play_paid N rs
  refine ⟨s, ?_, ?_⟩
  · intro p hp
    filter_upwards [good] with _ prepared l i hi
    have hi' : 0 ≤ i := (Int.natCast_nonneg _).trans hi
    have hx := (prepared.2 i hi' l).1 (Play.album l) rfl
    have ht := prepared.1 i
    refine hN (Play.mark l i) rfl ht hx ?_ p hp l
    change N (Play.sched.page i) ≤ i
    rcases le_total (Play.sched.ready i : ℤ) i with r | r
    · exact (Int.ofNat_le.mpr ht).trans r
    · rwa [Play.sched.frozen i r, Play.first, ← hcut]
  · intro r hr
    exact good.mono fun prepared l i hi k hk =>
      (prepared.2 i hi l).2 r hr k hk (Play.album l) rfl

/-! ### Assembly with the solver -/

variable [Script] [Solver] [Agenda]

theorem with_solver :
    ∃ _ : Play, Grants ∧ Solver.Scheduled := by
  obtain ⟨s, hp, hr⟩ := play (Solver.promise :: Agenda.promises) Agenda.reserves
  exact ⟨s, ⟨fun p h => hp p (.tail _ h), hr⟩, ⟨hp _ (.head _)⟩⟩

@[expose, instance_reducible] def chosen : Play := with_solver.choose

theorem grants : @Grants _ _ _ _ _ chosen := with_solver.choose_spec.1

theorem scheduled : @Solver.Scheduled _ _ _ _ _ _ chosen := with_solver.choose_spec.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.Scheduler.chosen
  SmoothBranching.ADS.Ext.Scheduler.grants
  SmoothBranching.ADS.Ext.Scheduler.scheduled

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Scheduler

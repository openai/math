module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysMint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysNeutralTicket
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin.SysNeutralEngine

/-!
# What can pay a return

With **net** wages we can price whole returns. Here:

* sort possible returns, with score estimates;
* isolate the lock events (pure-column sources);
* turn the Wallet laws of the unloaded solve into net wage
  estimates.

Used both in neutral training and for tuning on DC inputs
(ADS janchor). We concentrate on returns without shift degree;
we will be keeping only returns in lock coordinates by masking
the bills.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Stamp StampCalc

section

open ZoomCalc
open scoped FastAdd

open Pod Pod.Duty

variable [Zoom] [Request] [Design] [Forecast] {s : Stage} {b : Book}

/-- Possible returns kept after masking out shifts and probes.
We assign the empty-ink returns to the Reserve side. -/
structure Permit (s : Stage) (b : Book) (o : ℤˣ) (d : D) (m : Ink b.Wave) : Prop
    extends Private b o d m where
  size : d.size ≤ s.shelves
  count : Count b d m
  venue : d.grade .venue = 0
  blank : m = 0 → o = -1
  pure : b.Pure m

abbrev Afloat (d : D) : Prop :=
  d ≠ Degree.ofToken .reset ∧ d ≠ Degree.ofToken .needle

def Event (b : Book) (d : D) (m : Ink b.Wave) : Prop :=
  d = waves b m ∧ ∃ h u, b.dir h u = m

/-! ## Lock costs -/

/-- Gross cost of a lock on its side, lower of two prices
on the Tanner side. -/
abbrev deposit (s : Stage) (o : ℤˣ) : ℝ :=
  if o = 1 then s.H * s.tCost else signal s

/-- Gross cost allowing also the longer Tanner lock. -/
abbrev premium (s : Stage) (o : ℤˣ) : ℝ :=
  if o = 1 then (s.H + 1 : ℝ) * s.tCost else signal s

theorem store (s : Stage) : s.shelves ≤ s.storeCap := by
  apply Nat.cast_le (α := ℝ) |>.mp
  stamp_price

section
omit [Request] [Design] [Forecast]
variable (h : b.Lock)

theorem dir_pos : b.dir h 1 = (b.lock h).ink := by simp [Book.dir]
theorem dir_neg : b.dir h (-1) = (b.lock h).ink.flip := by simp [Book.dir]

theorem dir_card (u) : (b.dir h u).card = (b.lock h).len := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [dir_pos]; rfl
  · rw [dir_neg, Ink.card_flip]; rfl

theorem dir_amount (u w) :
    b.amount (b.dir h u) w = b.count (b.lock h) w := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · rw [dir_pos]; rfl
  · rw [dir_neg, Book.amount, Ink.flip, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter]
    rfl

theorem support_dir {u i} (hi : i ∈ b.dir h u) :
    i.2 ∈ (b.lock h).support := by
  rw [Word.mem_support_iff]
  rcases Int.units_eq_one_or u with rfl|rfl
  · exact ⟨i.1, dir_pos h ▸ hi⟩
  · rw [dir_neg] at hi
    exact ⟨-i.1, Ink.mem_flip.mp hi⟩

end

theorem side_dir (hb : b.Structural s) (h : b.Lock) (u i) (hi : i ∈ b.dir h u) :
    b.side i.2 = (b.lockTeam h).side :=
  congrArg Team.side (hb.lock_support h i.2 (support_dir h hi))

private abbrev upcharge (s : Stage) :=
  s.L * s.rCost - s.rCost

private theorem gross_eq (w : Weight) :
    gross s w = sideCost s w.side + if w = .resHi then upcharge s else 0 := by
  cases w with
  | resHi =>
    rw [ite_eq_left rfl]
    exact (add_sub_cancel _ _).symm
  | _ => rw [ite_eq_right (by decide), add_zero]; rfl

private theorem score_wave (s : Stage) {o} {m : Ink b.Wave}
    (hm : ∀ i ∈ m, b.side i.2 = o) :
    score s (waves b m) = m.card * (sideCost s o - tax s) +
      b.amount m .resHi * upcharge s := by
  induction m using Multiset.induction with
  | empty => simp [Book.amount]
  | cons i m ih =>
    have hi := hm i (Multiset.mem_cons_self _ _)
    rw [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Book.amount, Multiset.countP_cons,
      Nat.cast_add, add_mul, add_mul (_ : ℝ) (Nat.cast _), ← Multiset.singleton_add,
      waves_add, waves_singleton, score_add, score_one,
      ih (fun j hj => hm j (Multiset.mem_cons_of_mem hj)), salary, gross_eq,
      ← hi]
    unfold Book.amount Book.side
    split <;> simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul] <;>
      rw [add_sub_right_comm, add_comm, add_add_add_comm]

theorem score_dir [BookTheory] (hb : b.Structural s) (h : b.Lock) (u) :
    deposit s (b.lockTeam h).side - s.fy 1 ≤ score s (waves b (b.dir h u)) ∧
    score s (waves b (b.dir h u)) ≤ premium s (b.lockTeam h).side := by
  rw [score_wave s (side_dir hb h u), dir_card]
  rcases hb.lock_team h with hh|hh
  · rw [hh, dir_amount, (hb.res_count h hh).1, hb.decoding.reserve_len hh,
      show Team.reserve.side = (-1 : ℤˣ) from rfl, deposit, premium,
      ite_eq_right (by decide), ite_eq_right (by decide), sideCost_neg_side, Nat.cast_add,
      Nat.cast_ofNat, Nat.cast_ofNat]
    constructor <;> stamp_price s.weight_pos
  · have hn : b.amount (b.dir h u) .resHi = 0 := by
      refine Multiset.countP_eq_zero.mpr (fun i hi hw => ?_)
      have ho := side_dir hb h u i hi
      rw [hh, Book.side, hw] at ho
      contradiction
    rw [hh, hn, show Team.tanner.side = (1 : ℤˣ) from rfl, deposit, premium, ite_eq_left rfl, ite_eq_left rfl,
      Nat.cast_zero, zero_mul, add_zero, sideCost_pos_side]
    rcases hb.decoding.tanner_len hh with he|he
    · rw [he]; constructor <;> stamp_price s.weight_pos
    · rw [he, Nat.cast_add, Nat.cast_one]; constructor <;> stamp_price s.weight_pos

theorem deposit_le (s : Stage) (o) : deposit s o ≤ premium s o := by
  unfold deposit premium
  split
  · stamp_price s.weight_pos
  · exact le_rfl

namespace Permit

variable {o : ℤˣ} {d : D} {m : Ink b.Wave}

theorem store_cap (h : Permit s b o d m) : m.card ≤ s.storeCap :=
  (h.count.card_le.trans h.size).trans (store s)

/-! ## Tanner-side extras -/

/-- On the Tanner side even a single extra token earns almost
twice the wave salary. -/
theorem t_extra (h : Permit s b 1 d m) (he : d ≠ waves b m) :
    2 * s.tCost - expense s + score s (waves b m) ≤ score s d := by
  obtain ⟨i, hi⟩ : ∃ i, waves b m i < d i := by
    by_contra! k
    exact he (le_antisymm k h.count.waves_le)
  obtain t|i := i
  · have hp : 0 < d.grade t := (Nat.zero_le _).trans_lt hi
    have hw : ∀ w, t ≠ Token.wave w := fun w e => by
      subst t; exact hi.ne' (h.count w)
    apply le_trans _ (score_nonwave s h.count hp hw)
    refine add_le_add ?_ le_rfl
    cases t with
    | wave _ => exact False.elim (hw _ rfl)
    | venue => exact (hp.ne' h.venue).elim
    | pace e => rw [(h.pace e hp.ne').1]; exact le_rfl
    | reset =>
      have := h.reset hp.ne'; contradiction
    | needle | thru | shift => rw [salary]; stamp_price s.weight_pos
  · exact i.elim

variable [BookTheory]

theorem surplus (h : Permit s b o d m) (hb : b.Structural s)
    (hne : m.word ≠ 0) (hnot : ¬ Event b d m) :
    premium s o + 0.9 * s.rCost ≤ score s d := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · obtain ⟨-, ⟨k, u, hk, rfl⟩|hl⟩ :=
      hb.decoding.pure_tan h.store_cap h.pure hne h.atom
    · apply le_trans _ (h.t_extra (fun e => hnot ⟨e, k, u, rfl⟩))
      have hn := (score_dir hb k u).1
      rw [hk, show Team.tanner.side = (1 : ℤˣ) from rfl, deposit, ite_eq_left rfl] at hn
      rw [premium, ite_eq_left rfl]
      show _ ≤ _; stamp_calc s.weight_pos [hn]
    · apply le_trans _ (score_side s h.count h.atom hl)
      rw [premium, ite_eq_left rfl, Nat.cast_add, Nat.cast_ofNat, sideCost_pos_side]
      stamp_price s.weight_pos
  · obtain ⟨k, u, hk, hle, -⟩ := hb.decoding.pure_res h.store_cap h.pure hne h.atom
    have hh : waves b (b.dir k u) < d := by
      rcases lt_or_eq_of_le hle with hl|he
      · exact (waves_lt hl).trans_le h.count.waves_le
      · rw [he]
        exact lt_of_le_of_ne h.count.waves_le fun e => hnot ⟨e.symm, k, u, he⟩
    apply le_trans _ (score_surplus s hh)
    have hn := (score_dir hb k u).1
    rw [hk, show Team.reserve.side = (-1 : ℤˣ) from rfl, deposit, ite_eq_right (by decide)] at hn
    rw [premium, ite_eq_right (by decide)]
    show _ ≤ _; stamp_calc s.weight_pos [hn]

theorem dir_side (h : Permit s b o d m) (hb : b.Structural s)
    {k u} (he : b.dir k u = m) :
    (b.lockTeam k).side = o := by
  obtain ⟨i, hi⟩ : ∃ i, i ∈ m := by
    rw [← he, ← Multiset.card_pos_iff_exists_mem, dir_card]
    exact (hb.decoding.lock_len k).1
  exact (side_dir hb k u i (he.symm ▸ hi)).symm.trans (h.atom i hi)

theorem unbalanced (h : Permit s b o d m) (hb : b.Structural s) (hne : m.word ≠ 0) :
    deposit s o - s.fy 1 ≤ score s d := by
  by_cases he : Event b d m
  · obtain ⟨rfl, k, u, rfl⟩ := he
    rw [← h.dir_side hb rfl]
    exact (score_dir hb k u).1
  · apply le_trans _ (h.surplus hb hne he)
    stamp_calc s.weight_pos [deposit_le s o]

end Permit

/-! ## Balanced words and pair counting -/

section
omit [Zoom] [Request] [Design] [Forecast]
variable {A : Type} {m : Ink A}

private theorem doubled (h : m.word = 0) : ∃ n : Ink A, m = n + n.flip := by
  classical
  refine ⟨m.filter fun i => i.1 = 1, ?_⟩
  refine Multiset.ext.mpr ?_
  rintro ⟨u, i⟩
  have he := Ink.word_apply m i
  rw [h, Finsupp.zero_apply] at he
  have c : m.count (1, i) = m.count (-1, i) := by omega
  rcases Int.units_eq_one_or u with rfl|rfl <;>
    simp [show (-1 : ℤˣ) ≠ 1 by decide, c]

theorem balance_card (h : m.word = 0) : Even m.card := by
  obtain ⟨n, rfl⟩ := doubled h
  exact ⟨n.card, by simp⟩

theorem balance_count (h : m.word = 0) (P : A → Prop) [DecidablePred P] :
    Even (m.countP fun i => P i.2) := by
  obtain ⟨n, rfl⟩ := doubled h
  refine ⟨n.countP fun i => P i.2, ?_⟩
  rw [Multiset.countP_add, Ink.flip, Multiset.countP_map, ← Multiset.countP_eq_card_filter]

end

private theorem wave_salary_le {s : Stage} (w : Weight) :
    salary s (.wave w) = gross s w - tax s := rfl

omit [Request] [Design] [Forecast] in
theorem grade_waves (m : Ink b.Wave) (w) :
    Degree.grade (waves (σ := Empty) b m) (.wave w) = b.amount m w := by
  unfold Book.amount
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih =>
    rw [Multiset.countP_cons, ← Multiset.singleton_add, waves_add, waves_singleton,
      Degree.grade_add, Pi.add_apply, ih, Degree.grade_ofToken, add_comm]
    by_cases he : b.weight i.2 = w
    · rw [ite_eq_left he, he, MI.basis_self]
    · rw [ite_eq_right he, MI.basis_ne (fun e => he (Token.wave.inj e).symm)]

namespace Permit

variable {o : ℤˣ} {d : D} {m : Ink b.Wave}
variable (h : Permit s b o d m)
include h

theorem score_amount (w : Weight) {n : ℕ} (hn : n ≤ b.amount m w) :
    n * (gross s w - tax s) ≤ score s d := by
  rw [← wave_salary_le]
  exact score_count s (by rw [h.count w, grade_waves]; exact hn)

theorem balance_pay {i} (hi : i ∈ m) (hz : m.word = 0) :
    payout s (b.weight i.2) - s.fy 1 ≤ score s d := by
  let w := b.weight i.2
  have hp : 0 < b.amount m w := Multiset.countP_pos.mpr ⟨i, hi, rfl⟩
  have hn : 2 ≤ b.amount m w := by
    obtain ⟨k, hk⟩ : Even (b.amount m w) := balance_count hz fun j => b.weight j = w
    omega
  apply le_trans _ (h.score_amount w hn)
  rw [Nat.cast_ofNat]
  show payout s w - _ ≤ _
  stamp_calc s.weight_pos [(gross_near s w).2, (gross_near s w).2]

private theorem wave_pair (hne : m ≠ 0) (hz : m.word = 0) :
    sidePower s o - s.fy 1 ≤ score s (waves b m) := by
  have hc : 2 ≤ m.card := by
    have : 0 < m.card := Multiset.card_pos_iff_exists_mem.mpr
      (Multiset.exists_mem_of_ne_zero hne)
    obtain ⟨k, hk⟩ := balance_card hz
    omega
  apply le_trans _ (score_side s (count_waves b m) h.atom hc)
  rw [Nat.cast_ofNat]
  stamp_price s.weight_pos

theorem balance_pair (hne : m ≠ 0) (hz : m.word = 0) :
    sidePower s o - s.fy 1 ≤ score s d :=
  (h.wave_pair hne hz).trans (score_mono s h.count.waves_le)

/-- The surplus when a balanced return escapes to a high angle. -/
abbrev sky (s : Stage) (o : ℤˣ) :=
  if o = 1 then 4 * s.tCost - s.fy (s.v 212)
  else signal s + 0.9 * s.rCost

theorem sky_exposure (hz : m.word = 0) (he : ¬ b.Exposure s m) :
    sky s o ≤ score s d := by
  have hc := h.count.card_le.trans h.size
  rcases Int.units_eq_one_or o with rfl|rfl
  · have hn : ¬(m.countP fun i => b.team i.2 = .tanner) ≤ 2 :=
      fun k => he ⟨hc, hz, .inr ⟨h.atom, k⟩⟩
    have hn' : 4 ≤ m.card := by
      apply le_trans _ (Multiset.countP_le_card (fun i => b.team i.2 = .tanner) m)
      obtain ⟨k, hk⟩ := balance_count hz fun j => b.team j = .tanner
      omega
    apply le_trans _ (score_side s h.count h.atom hn')
    rw [sky, ite_eq_left rfl, sideCost_pos_side, Nat.cast_ofNat]
    stamp_price s.weight_pos
  · have hn : ¬b.amount m .resHi ≤ 4 := fun k => he ⟨hc, hz, .inl ⟨h.atom, k⟩⟩
    have hn' : 6 ≤ b.amount m .resHi := by
      obtain ⟨k, hk⟩ : Even (b.amount m .resHi) := balance_count hz fun j => b.weight j = .resHi
      omega
    apply le_trans _ (h.score_amount .resHi hn')
    rw [sky, ite_eq_right (by decide), gross, Nat.cast_ofNat]
    stamp_price s.weight_pos

theorem sky_not_slim (ha : Afloat d) (hz : m.word = 0) (hn : ¬ Slim d) :
    sky s o ≤ score s d := by
  by_cases ht : d.grade .thru = 0
  · have hn' : 0 < d.grade .needle := Nat.pos_of_ne_zero (fun e => hn ⟨ht, e⟩)
    rcases Int.units_eq_one_or o with rfl|rfl
    · have hm : m ≠ 0 := fun e => by have := h.blank e; contradiction
      apply le_trans _ (score_nonwave s h.count hn' (fun _ he => by cases he))
      apply le_trans _ (add_le_add le_rfl (h.wave_pair hm hz))
      rw [sky, ite_eq_left rfl, salary, sidePower_pos_side]
      stamp_price s.weight_pos
    · have hl : Degree.ofToken .needle < d :=
        lt_of_le_of_ne (MI.basis_le_iff.mpr hn') ha.2.symm
      apply le_trans _ (score_surplus s hl)
      rw [sky, ite_eq_right (by decide), score_one, salary]
      stamp_price s.weight_pos
  · apply le_trans _ (score_letter s (Nat.pos_of_ne_zero ht))
    rw [salary, sky]
    split <;> stamp_price s.weight_pos

end Permit

/-! ## Net wage guarantees

The return estimates here are reusable in two settings:

* the actual state of the returns (set `x=0`);
* **differences** of returns, when data change at extra prices
  `x`, possibly different for the two sides.

We keep also the harvest support. We work through `s.shelves`,
whatever cap the eventual tally uses.
-/

structure Routes (s : Stage) {b : Book} (T : Tree Empty b) : Prop where
  stage : s.Valid
  book : b.Valid s
  support {d m i p} :
    d.size ≤ s.shelves → p.Allowed s → T.read d m i p ≠ 0 →
    b.Pure m → ∃ o, Permit s b o d m
  pay {d m i a} :
    d.size ≤ s.shelves → T.pay d m i a ≠ 0 → a ∈ m
  blank {d i a} :
    d.size ≤ s.shelves → T.jump d 0 i a ≠ 0 → Afloat d → ¬ Slim d
  lifts {d p} :
    d.size ≤ s.shelves → p.Allowed s →
      Lifts (fun mi : Ink b.Wave × Beat => T.read d mi.1 mi.2 p)

structure Voyage (s : Stage) {b : Book} (x : ℤˣ → ℝ) (T : Tree Empty b) : Prop
    extends Routes s T where
  fare {o d m p} (i : Beat) : Permit s b o d m → d.grade .shift = 0 → p.Allowed s →
    Price (score s d + m.card * s.volume + x o) (T.read d m i p)

theorem Routes.sub {T T' : Tree Empty b}
    (h : Routes s T) (h' : Routes s T') :
    Routes s (T - T') where
  stage := h.stage
  book := h.book
  support {d m i p} hd hp ne := by
    by_cases e : T.read d m i p = 0
    · exact h'.support hd hp (show T'.read d m i p ≠ 0 from fun k =>
        ne (sub_eq_zero.mpr (e.trans k.symm)))
    · exact h.support hd hp e
  pay {d m i a} hd ne := by
    by_cases e : T.pay d m i a = 0
    · exact h'.pay hd (fun k => ne (sub_eq_zero.mpr (e.trans k.symm)))
    · exact h.pay hd e
  blank {d i a} hd ne := by
    by_cases e : T.jump d 0 i a = 0
    · exact h'.blank hd (fun k => ne (sub_eq_zero.mpr (e.trans k.symm)))
    · exact h.blank hd e
  lifts hd hp := (h.lifts hd hp).sub (h'.lifts hd hp)

abbrev Gates (b : Book) := D → Ink b.Wave → KC

theorem Routes.cellwise {T : Tree Empty b} (h : Routes s T)
    {k} (hk : k ≤ s.shelves) {f : Gates b} (hf : Cellwise b k f)
    (i) {p : Path b} (hp : p.Allowed s) :
    Cellwise b k (fun d m => f d m * T.read d m (i - b.cue m) p) :=
  Tree.cellwise_tally h.book h.stage hf i (fun _ hd =>
    (h.lifts (hd.trans hk) hp).mono (Set.subset_univ _))

structure NetGate (s : Stage) {b : Book} (f : Gates b) : Prop where
  cellwise : Cellwise b s.shelves f
  price (d m) : Price 0 (f d m)
  mask {d m} :
    d.size ≤ s.shelves → m.card ≤ s.shelves → f d m ≠ 0 →
    d.grade .shift = 0 ∧ b.Pure m

namespace NetGate
variable {f g : Gates b}

theorem cells (h : NetGate s f) {k} (hk : k ≤ s.shelves) :
    Cellwise b k f :=
  fun d hd => (h.cellwise d (hd.trans hk)).mono fun _ hm =>
    (show _ ≤ k from hm).trans hk

theorem sub (h : NetGate s f) (h' : NetGate s g) :
    NetGate s (fun d m => f d m - g d m) where
  cellwise d hd := (h.cellwise d hd).sub (h'.cellwise d hd)
  price d m := (h.price d m).sub (h'.price d m)
  mask {d m} hd hm ne := by
    by_cases e : f d m = 0
    · exact h'.mask hd hm (fun k => ne (sub_eq_zero.mpr (e.trans k.symm)))
    · exact h.mask hd hm e

end NetGate

variable {T T' : Tree Empty b} {x : ℤˣ → ℝ}

omit [Request] [Design] [Forecast] in
theorem tally_difference (T T' : Tree Empty b) (k f) :
    (T - T').tally k f = T.tally k f - T'.tally k f := by
  funext i p
  rw [Pi.sub_apply, Pi.sub_apply, Tree.tally, Tree.tally, Tree.tally, ← settle_sub]
  exact settle_congr (fun d _ m _ => mul_sub _ _ _)

theorem Voyage.price_weighted [GenericTheory] (h : Voyage s x T)
    {k} (hk : k ≤ s.shelves) {f : Gates b} (hf : NetGate s f)
    {g : Gates b} (hg : Cellwise b k g)
    {i} {p : Path b} (hp : p.Allowed s) {P : ℝ}
    (hfee : ∀ {o d m j}, Permit s b o d m → d.grade .shift = 0 →
      f d m ≠ 0 → T.read d m j p ≠ 0 → Price (P - (score s d + x o)) (g d m)) :
    Price P (T.tally k (fun d m => f d m * g d m) i p) := by
  refine price_settle h.book.toStructural (h.cellwise hk
    (fun d hd => (hf.cells hk d hd).mul (hg d hd)) i hp) ?_
  intro d hd m hm
  by_cases hf0 : f d m = 0
  · rw [hf0, zero_mul, zero_mul]; exact .zero
  obtain ⟨shift, pure⟩ := hf.mask (hd.trans hk) (hm.trans hk) hf0
  by_cases he : T.read d m (i - b.cue m) p = 0
  · rw [he, mul_zero]; exact .zero
  obtain ⟨o, ho⟩ := h.support (hd.trans hk) hp he pure
  refine (((hf.price _ _).mul (hfee ho shift hf0 he)).mul (h.fare _ ho shift hp)).mono ?_
  rw [zero_add, add_right_comm (score s d) (_ * _), ← add_assoc, sub_add_cancel]

theorem Voyage.price [GenericTheory] (h : Voyage s x T)
    {k} (hk : k ≤ s.shelves) {f : Gates b} (hf : NetGate s f)
    {i} {p : Path b} (hp : p.Allowed s) {P : ℝ}
    (hfee : ∀ {o d m j}, Permit s b o d m → d.grade .shift = 0 →
      f d m ≠ 0 → T.read d m j p ≠ 0 → P ≤ score s d + x o) :
    Price P (T.tally k f i p) := by
  simpa only [mul_one] using h.price_weighted hk hf (g := fun _ _ => 1) (i := i)
    (fun _ _ => .const _) hp (P := P) (fun ho hs nonzero ne =>
      Price.one.mono (sub_nonpos.mpr (hfee ho hs nonzero ne)))

/-! ## Voyages of the unloaded solve -/

variable {w w' : ℝ} {π π' : Prism s b} {r r' : Row b}

omit [Request] [Design] [Forecast] in
private theorem normalizeSide {d : D} {m}
    (h : ∃ o, Private b o d m) :
    ∃ o, Private b o d m ∧ (m = 0 → o = -1) := by
  obtain ⟨o, h⟩ := h
  by_cases e : m = 0
  · subst m
    refine ⟨-1, ⟨fun i hi => ?_, fun f hf => ((h.pace f hf).2 rfl).elim, fun _ => rfl⟩,
      fun _ => rfl⟩
    contradiction
  · exact ⟨o, h, fun he => (e he).elim⟩

section
variable [ColdTheory]

theorem routes (hπ : π.Valid) (hr : r.Valid s w) :
    Routes s (π.brew r) where
  stage := hπ.stage
  book := hπ.book
  support {d m i p} hd hp hn pure := by
    have hf := ((hπ.sound hr).harvest hd).support m i p hp hn
    obtain ⟨o, ho, blank⟩ := normalizeSide (hf.private_side (Degree.dry_empty _))
    exact ⟨o, ho, hd, hf.count, hf.venue (Degree.dry_empty _), blank, pure⟩
  pay hd hn := (((hπ.sound hr).harvest hd).pay _ _ _ hn).1
  blank {d _i _a} hd hn ha sl := by
    apply hn
    rw [(hπ.sound hr).jump_reset hd sl, ite_eq_right (fun e => ha.1 e.1)]
    rfl
  lifts hd hp := ((hπ.sound hr).harvest hd).lifts_read hp

theorem voyage (hπ : π.Valid) (hr : r.Valid s w)
    (h : (wage s b).Pays r) :
    Voyage s 0 (π.brew r) where
  toRoutes := routes hπ hr
  fare i ho _ hp := by
    rw [bill s ho.count ho.venue, Pi.zero_apply, add_zero]
    exact ((hπ.sound hr).paid _ _ ho.size .all _ h).read i _ hp

end

/-! ## Locality

Since returns through a given side don't need strike or pace on the
other side, we can use side-wise variations for paying. Likewise, if
there are no waves we can omit strike and pace entirely. We use
homogeneity for this.
-/

/-- Wage plus movement prices. -/
structure Pays (s : Stage) {b : Book} (x : ℤˣ → ℝ) (r : Row b) : Prop where
  strike (a) : Price ((wage s b).strike a + x (b.side a.2)) (r.strike a)
  pace (i) : Price ((wage s b).pace (b.side i) + x (b.side i)) (r.pace i)
  reset (o) : Price ((wage s b).reset + x o) r.reset
  thru (o) : Price ((wage s b).thru + x o) r.thru
  needle (o) : Price ((wage s b).needle + x o) r.needle

private def veil (b : Book) (o : Option ℤˣ) : Scale b where
  strike a := if some (b.side a.2) = o then 1 else 0
  pace e := if some e = o then 1 else 0
  reset := 1
  thru := 1
  needle := 1

omit [Request] [Design] [Forecast] in
private theorem veil_sub (o) :
    (veil b o).act (r - r') = (veil b o).act r - (veil b o).act r' := by
  refine Row.ext (funext fun _ => ?_) (funext fun _ => ?_) ?_ ?_ ?_ <;>
    exact smul_sub _ _ _

private theorem veil_lifts (hb : b.Structural s) (o) :
    Lifts (veil b o).strike :=
  LiftsOn.id.snd.post (hb.lifts_side.standard fun e => if some e = o then (1 : KC) else 0)

theorem pays_iff :
    Pays s 0 r ↔ (wage s b).Pays r :=
  ⟨fun h => ⟨h.strike, h.pace, fun X _ => h.reset 1 X, h.thru 1, h.needle 1⟩,
    fun h => ⟨h.strike, h.pace, fun _ X => h.reset X trivial, fun _ => h.thru, fun _ => h.needle⟩⟩

private theorem Pays.veiled (h : Pays s x r) (o : ℤˣ) :
    (wage s b).Pays ((veil b (some o)).act r) Set.univ (x o) := by
  unfold Scale.act veil
  simp only [one_smul]
  refine ⟨fun a => ?_, fun i => ?_, fun X _ => h.reset o X, h.thru o, h.needle o⟩
  · dsimp only
    split
    next e => rw [one_smul, ← Option.some.inj e]; exact h.strike _
    next => rw [zero_smul]; exact .zero
  · dsimp only
    split
    next e => rw [one_smul, ← Option.some.inj e]; exact h.pace _
    next => rw [zero_smul]; exact .zero

private theorem veil_one {o d m} (h : Permit s b o d m)
    {u} (hu : m ≠ 0 → some o = u) : (veil b u).prod d m = 1 := by
  unfold Scale.prod
  have law : ∀ {a b : KC}, a = 1 → b = 1 → a * b = 1 := by rintro _ _ rfl rfl; rw [mul_one]
  refine law (Multiset.prod_eq_one fun z hz => ?_)
    (Finset.prod_eq_one fun a _ => ?_)
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hz
    have hm : m ≠ 0 := by rintro rfl; contradiction
    exact ite_eq_left (by rw [h.atom i hi, hu hm])

  · by_cases he : d.grade a = 0
    · rw [he, pow_zero]
    · suffices (veil b u).token a = 1 by rw [this, one_pow]
      cases a with
      | pace f =>
        obtain ⟨rfl, hm⟩ := h.pace f he
        exact ite_eq_left (hu hm)
      | _ => rfl

variable [ColdTheory]

private theorem read_veil (hπ : π.Valid) (hr : r.Valid s w)
    {o d m} (h : Permit s b o d m) (i) {p : Path b} (hp : p.Allowed s) {u}
    (hu : m ≠ 0 → some o = u) :
    (π.brew ((veil b u).act r)).read d m i p = (π.brew r).read d m i p := by
  have e := (((hπ.sound hr).natural d m i h.size).scale _
    (veil_lifts hπ.book.toStructural u)).read p hp
  rwa [veil_one h hu, one_mul] at e

theorem voyage_sub
    (hπ : π.Valid) (hr : r.Valid s w) (h : (wage s b).Pays r)
    (hπ' : π'.Valid) (hr' : r'.Valid s w') (h' : (wage s b).Pays r')
    (diff : Pays s x (r - r'))
    (near : ∀ d : D, d.grade .shift = 0 → ∀ o, Cold.Near π π' d (x o)) :
    Voyage s x (π.brew r - π'.brew r') where
  toRoutes := (routes hπ hr).sub (routes hπ' hr')
  fare {o d m p} i ho hs hp := by
    have valid := ColdTheory.handbook hπ.stage hπ.book
    have lk := veil_lifts hπ.book.toStructural (some o)
    have vv := diff.veiled o
    rw [veil_sub] at vv
    rw [bill s ho.count ho.venue]
    change Price _ ((π.brew r).read d m i p - (π'.brew r').read d m i p)
    rw [← read_veil hπ hr ho i hp (fun _ => rfl),
      ← read_veil hπ' hr' ho i hp (fun _ => rfl)]
    exact ((hπ.sound (valid.scale hr _ lk)).lip d m ho.size .all _ (x o) hπ' (valid.scale hr' _ lk)
      ((pays_iff.mpr h).veiled o) ((pays_iff.mpr h').veiled o) (near d hs o) vv).read i _ hp

theorem read_blank (hπ : π.Valid) (hr : r.Valid s w) (hr' : r'.Valid s w')
    (reset : r.reset = r'.reset) (thru : r.thru = r'.thru) (needle : r.needle = r'.needle)
    {o d} (h : Permit s b o d 0)
    (i) {p : Path b} (hp : p.Allowed s) :
    (π.brew r - π.brew r').read d 0 i p = 0 := by
  change (π.brew r).read d 0 i p - (π.brew r').read d 0 i p = 0
  have hu : (0 : Ink b.Wave) ≠ 0 → some o = none := fun e => (e rfl).elim
  have he : (veil b none).act r = (veil b none).act r' := by
    simp [Scale.act, veil, reset, thru, needle]
  rw [← read_veil hπ hr h i hp hu, ← read_veil hπ hr' h i hp hu, he, sub_self]

end

/-!
# The costs of taking selected returns

Here we apply the net wages to particular selections (masks)
needed in the neutral equations and in tuning (ADS janchor).

Prices have the same form for static quantities and differences,
and we are often pricing an error left over after removing a whole
side's balanced return (`foil`). The few prices here include a
special **outside-angle** estimate: e.g. for a difference, on
jump entries outside both angular widths. Here angular suppression
and the wages give us the precision to isolate the events themselves.
-/

section

open ZoomCalc
open scoped FastAdd
open Pod Pod.Duty

variable [Zoom] {b : Book} {d : D} {m : Ink b.Wave}

open Classical in
/-- Aft mask: leaving out singleton-degree direct costs. -/
def aft (b : Book) : Gates b := fun d m => if Afloat d then b.neutralMask d m else 0

open Classical in
/-- Event mask, optionally on just the Reserve team. -/
def ticketGate (b : Book) (R : Prop) : Gates b :=
  fun d m => if d = waves b m ∧ (∃ h u, b.dir h u = m ∧ (R → b.lockTeam h = .reserve))
    then 1 else 0

variable [Request] [Design] [Forecast] {s : Stage}

/-! ## Permits evaluate masks -/

theorem neutral_one {o} (h : Permit s b o d m) (hs : d.grade .shift = 0) :
    b.neutralMask d m = 1 :=
  ite_eq_left ⟨hs, h.pure⟩

theorem afloat_one {o} (h : Permit s b o d m) (hs : d.grade .shift = 0) (ha : Afloat d) :
    aft b d m = 1 :=
  (ite_eq_left ha).trans (neutral_one h hs)

theorem foil_one {o} (h : Permit s b o d m) (hs : d.grade .shift = 0)
    (hne : m ≠ 0) (hz : m.word = 0) :
    b.foil o d m = 1 :=
  ite_eq_left ⟨hs, hne, hz, h.atom⟩

theorem foil_off {o} (h : Permit s b o d m) {o'} (hn : o' ≠ o) :
    b.foil o' d m = 0 := by
  unfold Book.foil
  refine ite_eq_right fun ⟨_, hm, _, g⟩ => ?_
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero hm
  exact hn ((g i hi).symm.trans (h.atom i hi))

theorem both_foils {o} (h : Permit s b o d m) (hs : d.grade .shift = 0)
    (hne : m ≠ 0) (hz : m.word = 0) :
    b.foil (-1) d m + b.foil 1 d m = 1 := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · rw [foil_one h hs hne hz, foil_off h (by decide), zero_add]
  · rw [foil_one h hs hne hz, foil_off h (by decide), add_zero]

omit [Request] [Design] [Forecast] in
/-- A singleton non-wave degree can't carry any waves. -/
theorem empty_ink (hc : Count b d m) (ha : ¬ Afloat d) : m = 0 := by
  have hv (w) : d.grade (.wave w) = 0 := by
    rcases not_and_or.mp ha with h|h <;>
      rw [not_not.mp h, Degree.grade_ofToken, MI.basis_ne (by simp)]
  by_contra ne
  obtain ⟨i, hi⟩ := Multiset.exists_mem_of_ne_zero ne

  have hp : 0 < b.amount m (b.weight i.2) := Multiset.countP_pos.mpr ⟨i, hi, rfl⟩
  rw [← grade_waves, ← hc _, hv] at hp
  exact lt_irrefl _ hp

theorem Permit.afloat {o} (h : Permit s b o d m) (hn : m ≠ 0) :
    Afloat d :=
  of_not_not (fun ha => hn (empty_ink h.count ha))

/-! ## Net gate laws -/

section
variable [BookTheory] (hb : b.Structural s)
include hb

theorem neutralGate : NetGate s b.neutralMask where
  cellwise d _ := by
    classical
    unfold Book.neutralMask
    refine ((LiftsOn.const _).and ?_).if_then_else (.const _) (.const _)
    exact hb.decoding.lifts_pure.mono (fun _ hm =>
      (show _ ≤ s.shelves from hm).trans (store s))
  price d m := by
    rw [Book.neutralMask]
    split
    · exact .one
    · exact .zero
  mask _ _ ne := of_not_not fun e => ne (ite_eq_right e)

theorem neutral_flip (d) {m : Ink b.Wave} (hm : m.card ≤ s.shelves) :
    b.neutralMask d m.flip = b.neutralMask d m := by
  classical
  exact if_congr (and_congr_right fun _ => hb.decoding.pure_flip (hm.trans (store s))) rfl rfl

theorem aftGate : NetGate s (aft b) where
  cellwise d hd := by
    classical
    exact (LiftsOn.const _).if_then_else ((neutralGate hb).cellwise d hd) (.const _)
  price d m := by
    rw [aft]
    split
    · exact (neutralGate hb).price _ _
    · exact .zero
  mask hd hm ne := by
    unfold aft at ne
    split at ne
    · exact (neutralGate hb).mask hd hm ne
    · contradiction

theorem foilGate (o) : NetGate s (b.foil o) where
  cellwise d _ := by
    classical
    unfold Book.foil
    refine LiftsOn.if_then_else ?_ (.const _) (.const _)
    refine (LiftsOn.const _).and (((LiftsOn.id.eq (.const _)).not).and
      ((LiftsOn.id.ink_word.eq (.const _)).and (LiftsOn.id.ms_all ?_)))
    exact (LiftsOn.id.snd.snd.post hb.lifts_side).eq (.const o)
  price d m := by
    rw [Book.foil]
    split
    · exact .one
    · exact .zero
  mask {d m} _ hm ne := by
    unfold Book.foil at ne
    split at ne
    next h => exact ⟨h.1, hb.decoding.pure_of_word_zero (hm.trans (store s)) h.2.2.1⟩
    next => contradiction

theorem eventGate (R) :
    NetGate s (ticketGate b R) where
  cellwise d _ := by
    classical
    unfold ticketGate
    refine LiftsOn.if_then_else ?_ (.const _) (.const _)
    refine ((LiftsOn.const _).eq ((lifts_waves hb.lifts_weight).mono (Set.subset_univ _))).and ?_
    refine LiftsOn.ex_tab (P := fun p : Ink b.Wave × b.Lock =>
      ∃ u, b.dir p.2 u = p.1 ∧ (R → b.lockTeam p.2 = .reserve)) ?_
    let : Tabular ℤˣ := Tabular.finite
    refine LiftsOn.ex_tab (P := fun p : (Ink b.Wave × b.Lock) × ℤˣ =>
      b.dir p.1.2 p.2 = p.1.1 ∧ (R → b.lockTeam p.1.2 = .reserve)) ?_
    exact (((LiftsOn.id.fst.snd.pair LiftsOn.id.snd).post hb.decoding.lifts_dir).eq
      LiftsOn.id.fst.fst).and ((LiftsOn.const _).imp
      ((LiftsOn.id.fst.snd.post hb.lifts_lockTeam).eq (.const _)))
  price d m := by
    rw [ticketGate]
    split
    · exact .one
    · exact .zero
  mask {d m} _ _ ne := by
    unfold ticketGate at ne
    split at ne
    next h =>
      obtain ⟨rfl, k, u, rfl, _⟩ := h
      exact ⟨waves_support b _ (fun w he => by cases he), hb.decoding.pure_dir k u⟩
    next => contradiction

theorem word_dir_ne (h : b.Lock) (u) : (b.dir h u).word ≠ 0 := by
  intro e
  have e' : b.dir h u = 0 := by
    unfold Book.dir at *
    exact Word.ink_eq_zero.mpr ((Word.word_ink _).symm.trans e)
  exact ((hb.decoding.lock_len h).1.ne'
    (by rw [← dir_card h u, e']; rfl))

theorem ticket_balanced (R) (hz : m.word = 0) :
    ticketGate b R d m = 0 :=
  ite_eq_right (fun ⟨_, k, u, e, _⟩ => word_dir_ne hb k u (e.symm ▸ hz))

theorem ticket_r (h : Permit s b (-1) d m) (he : Event b d m) :
    ticketGate b True d m = 1 := by
  obtain ⟨hw, k, u, hk⟩ := he
  refine ite_eq_left ⟨hw, k, u, hk, fun _ => ?_⟩
  have ho := h.dir_side hb hk
  exact (hb.lock_team k).resolve_right (fun e => by rw [e] at ho; contradiction)

end

omit [Request] [Design] [Forecast] in
theorem ticket_not_event (R) (he : ¬ Event b d m) : ticketGate b R d m = 0 :=
  ite_eq_right (fun ⟨hw, k, u, e, _⟩ => he ⟨hw, k, u, e⟩)

omit [Request] [Design] [Forecast] in
theorem ticket_all (he : Event b d m) : ticketGate b False d m = 1 := by
  obtain ⟨hw, k, u, e⟩ := he
  exact ite_eq_left ⟨hw, k, u, e, False.elim⟩

/-! ## Billing estimates -/

section
variable (s)

theorem payout_r (w : Weight) (hw : w.side = -1) :
    payout s w ≤ 2 * (s.L * s.rCost) := by
  cases w with
  | resHi => exact le_rfl
  | soloT | tanPort | tanNode => contradiction
  | _ => rw [payout, Params.amplitude]; stamp_price s.weight_pos

theorem payout_all (w : Weight) :
    payout s w ≤ 2 * s.tCost + s.fy 1 := by
  cases w <;> rw [payout, Params.amplitude] <;> stamp_price s.weight_pos

/-- An unbalanced lock configuration has ample extra wages, even
allowing two copies of the payer's power price. -/
theorem payout_surplus (w : Weight) :
    2 * payout s w + sidePower s w.side + s.rCost ≤ deposit s w.side := by
  rcases Int.units_eq_one_or w.side with h|h
  · rw [h, sidePower_pos_side, deposit, ite_eq_left rfl]
    show _ ≤ _
    stamp_calc s.weight_pos [payout_all s w, payout_all s w]
  · rw [h, sidePower_neg_side, deposit, ite_eq_right (by decide)]
    show _ ≤ _
    stamp_calc s.weight_pos [payout_r s w h, payout_r s w h]

theorem side_minimum (o) : 2 * s.rCost ≤ sidePower s o :=
  mul_le_mul_of_nonneg_left (sideCost_ge s o) zero_le_two

theorem deposit_minimum (o) : signal s ≤ deposit s o := by
  unfold deposit
  split
  · stamp_price s.weight_pos
  · exact le_rfl

theorem payout_nonneg (w) : 0 ≤ payout s w := by
  stamp_calc s.weight_pos [payout_ge s w, side_minimum s w.side]

theorem payout_deposit (w) : payout s w ≤ deposit s w.side := by
  stamp_calc s.weight_pos [payout_surplus s w, payout_nonneg s w, side_minimum s w.side]

end

namespace Voyage

variable [GenericTheory] [BookTheory]
variable {T : Tree Empty b} {x : ℤˣ → ℝ}
variable (h : Voyage s x T) {k} (hk : k ≤ s.shelves)
include h hk

theorem pay_price (i) (a) :
    Price (payout s (b.weight a.2) - s.fy 1 + x (b.side a.2))
      ((T.tally k b.neutralMask).pay i a) := by
  refine h.price hk (neutralGate h.book.toStructural) (p := .pay a) trivial ?_
  intro o d m j ho _ _ hp
  have ha := h.toRoutes.pay (a := a) ho.size hp
  rw [ho.atom a ha]
  refine add_le_add ?_ le_rfl
  by_cases hz : m.word = 0
  · exact ho.balance_pay ha hz
  · apply le_trans _ (ho.unbalanced h.book.toStructural hz)
    rw [← ho.atom a ha]
    exact sub_le_sub_right (payout_deposit s _) _

theorem pay_residual (i) (a) :
    Price (deposit s (b.side a.2) - s.fy 1 + x (b.side a.2))
      ((T.tally k b.neutralMask - T.tally k (b.foil (b.side a.2))).pay i a) := by
  rw [← T.tally_sub]
  have hb := h.book.toStructural
  refine h.price hk ((neutralGate hb).sub (foilGate hb _)) (p := .pay a) trivial ?_
  intro o d m j ho hs hn hp
  have ha := h.toRoutes.pay (a := a) ho.size hp
  have hm : m ≠ 0 := by rintro rfl; contradiction
  rw [ho.atom a ha] at hn ⊢
  exact add_le_add (ho.unbalanced hb (fun hz =>
    hn (by rw [neutral_one ho hs, foil_one ho hs hm hz, sub_self]))) le_rfl

/-- Useful when varying only strike and pace. -/
theorem residual (i) (p : Path b) (hp : p.Allowed s)
    (blank : ∀ {o d j}, Permit s b o d 0 → T.read d 0 j p = 0)
    {P : ℝ} (fee : ∀ o, P ≤ deposit s o - s.fy 1 + x o) :
    Price P ((T.tally k b.neutralMask - T.tally k (b.foil (-1)) -
      T.tally k (b.foil 1)) i p) := by
  rw [← T.tally_sub, ← T.tally_sub]
  have hb := h.book.toStructural
  refine h.price hk (((neutralGate hb).sub (foilGate hb _)).sub (foilGate hb _)) hp ?_
  intro o d m j ho hs hn ht
  have hm : m ≠ 0 := by
    rintro rfl; exact ht (blank ho)
  apply (fee o).trans
  exact add_le_add (ho.unbalanced hb (fun hz => hn (by
    rw [neutral_one ho hs, sub_sub, both_foils ho hs hm hz, sub_self]))) le_rfl

/-! ### Jump estimates

We usually work with the direct costs removed (aft).
-/

end Voyage

omit [Request] [Design] [Forecast] in
private theorem afloat_of {d} (hn : aft b d m ≠ 0) : Afloat d :=
  of_not_not (fun ha => hn (ite_eq_right ha))

omit [Request] [Design] [Forecast] in
private theorem foil_empty (d o) : b.foil o d 0 = 0 :=
  ite_eq_right fun h => h.2.1 rfl

omit [Request] [Design] [Forecast] in
private theorem aft_zero (ha : ¬ Afloat d) : aft b d m = 0 :=
  ite_eq_right ha

theorem Permit.blank_price (h : Permit s b (-1) d 0)
    (ha : Afloat d) (hn : ¬ Slim d) :
    deposit s (-1) - s.fy 1 ≤ score s d := by
  apply le_trans _ (h.sky_not_slim ha rfl hn)
  rw [deposit, Permit.sky, ite_eq_right (by decide), ite_eq_right (by decide)]
  stamp_price s.weight_pos

/-- The spread condition on movement prices (part of `Split`). -/
def Across (s : Stage) (x : ℤˣ → ℝ) : Prop :=
  signal s + slack s + x (-1) ≤ 4 * s.tCost + x 1

theorem Across.flat (s : Stage) (p : ℝ) : Across s (fun _ => p) := by
  unfold Across
  stamp_price s.weight_pos

section
variable {x : ℤˣ → ℝ}

private theorem Across.t_deposit (h : Across s x) :
    signal s + slack s / 2 + x (-1) ≤ deposit s 1 - s.fy 1 + x 1 := by
  unfold Across at h
  rw [deposit, ite_eq_left rfl]
  show _ ≤ _
  stamp_calc s.weight_pos [h]

private theorem Across.deposit_le (h : Across s x) (o) :
    signal s - s.fy 1 + x (-1) ≤ deposit s o - s.fy 1 + x o := by
  rcases Int.units_eq_one_or o with rfl|rfl
  · exact le_trans (by stamp_price s.weight_pos) h.t_deposit
  · exact le_rfl

private theorem Across.sky (h : Across s x) (o) :
    signal s + slack s / 2 + x (-1) ≤ Permit.sky s o + x o := by
  unfold Across at h
  unfold Permit.sky
  rcases Int.units_eq_one_or o with rfl|rfl
  · rw [ite_eq_left rfl]; show _ ≤ _; stamp_calc s.weight_pos [h]
  · rw [ite_eq_right (by decide)]; stamp_price s.weight_pos

end

variable {T T' : Tree Empty b}

/-- No exposed terms up here. -/
def Loft (s : Stage) {b : Book} (T : Tree Empty b) (a : Soft.Mark) : Prop :=
  ∀ {d m i}, d.size ≤ s.shelves → Slim d → b.Exposure s m → T.jump d m i a = 0

theorem Loft.sub {a} (h : Loft s T a) (h' : Loft s T' a) :
    Loft s (T - T') a :=
  fun hsize sl he => sub_eq_zero.mpr ((h hsize sl he).trans (h' hsize sl he).symm)

private theorem Loft.sky {a} (h : Loft s T a)
    {o i} (ho : Permit s b o d m)
    (ha : Afloat d) (hz : m.word = 0)
    (ne : T.jump d m i a ≠ 0) :
    Permit.sky s o ≤ score s d := by
  by_cases sl : Slim d
  · exact ho.sky_exposure hz fun he => ne (h ho.size sl he)
  · exact ho.sky_not_slim ha hz sl

namespace Voyage

variable [GenericTheory] [BookTheory]
variable {x : ℤˣ → ℝ} (h : Voyage s x T) {k} (hk : k ≤ s.shelves)
include h hk

theorem jump_residual (hx : Across s x) (i) :
    Price (signal s - s.fy 1 + x (-1))
      ((T.tally k (aft b) - T.tally k (b.foil (-1)) - T.tally k (b.foil 1)).jump i) := by
  rw [← T.tally_sub, ← T.tally_sub]
  intro a
  have hb := h.book.toStructural
  refine h.price hk (((aftGate hb).sub (foilGate hb _)).sub (foilGate hb _))
    (p := .jump a) trivial ?_
  intro o d m j ho hs hn ht
  apply (hx.deposit_le o).trans
  refine add_le_add ?_ le_rfl

  by_cases e : m = 0
  · subst m
    obtain rfl := ho.blank rfl
    rw [foil_empty, foil_empty, sub_zero, sub_zero] at hn
    have ha := afloat_of hn
    exact ho.blank_price ha (h.blank ho.size ht ha)
  · exact ho.unbalanced hb (fun hz => hn (by
      rw [afloat_one ho hs (ho.afloat e), sub_sub, both_foils ho hs e hz, sub_self]))

/-- Jump outside. -/
theorem jump_loft (hx : Across s x) (i) {a} (ha : Loft s T a) :
    Price (signal s - s.fy 1 + x (-1)) ((T.tally k (aft b)).jump i a) := by
  have hb := h.book.toStructural
  refine h.price hk (aftGate hb) (p := .jump a) trivial ?_
  intro o d m j ho _ hn ht
  by_cases hz : m.word = 0
  · apply le_trans _ (add_le_add (ha.sky ho (afloat_of hn) hz ht) le_rfl)
    apply le_trans _ (hx.sky _)
    stamp_price s.weight_pos
  · exact (hx.deposit_le o).trans (add_le_add (ho.unbalanced hb hz) le_rfl)

/-- Jump outside to lock-column precision. -/
theorem beyond (hx : Across s x)
    (i) {a} (ha : Loft s T a) :
    Price (signal s + slack s / 2 + x (-1))
      ((T.tally k (aft b) - T.tally k (ticketGate b True)).jump i a) := by
  rw [← T.tally_sub]
  have hb := h.book.toStructural
  refine h.price hk ((aftGate hb).sub (eventGate hb True)) (p := .jump a) trivial ?_
  intro o d m j ho hs hn ht
  by_cases hz : m.word = 0
  · rw [ticket_balanced hb _ hz, sub_zero] at hn

    exact (hx.sky o).trans (add_le_add (ha.sky ho (afloat_of hn) hz ht) le_rfl)
  rcases Int.units_eq_one_or o with rfl|rfl
  · exact hx.t_deposit.trans (add_le_add (ho.unbalanced hb hz) le_rfl)
  · have hm : m ≠ 0 := by rintro rfl; exact hz rfl
    have he : ¬ Event b d m := fun he => hn (by
      rw [afloat_one ho hs (ho.afloat hm), ticket_r hb ho he, sub_self])
    apply le_trans _ (add_le_add (ho.surplus hb hz he) le_rfl)
    rw [premium, ite_eq_right (by decide)]
    stamp_price s.weight_pos

end Voyage

/-- Pricing jump variation along the pilot, not using any finer
cancellations. -/
theorem jump_basic [GenericTheory] [BookTheory] {x : ℝ}
    (h : Voyage s (fun _ => x) T) {k} (hk : k ≤ s.shelves) (i) :
    Price (2 * s.rCost - s.fy 1 + x) ((T.tally k (aft b)).jump i) := by
  intro a
  have hb := h.book.toStructural
  refine h.price hk (aftGate hb) (p := .jump a) trivial ?_
  intro o d m j ho _ hn ht
  have dep : 2 * s.rCost ≤ deposit s o :=
    le_trans (by stamp_price s.weight_pos) (deposit_minimum s o)
  refine add_le_add ?_ le_rfl
  by_cases e : m = 0
  · subst m
    obtain rfl := ho.blank rfl
    have ha := afloat_of hn
    exact (sub_le_sub dep le_rfl).trans (ho.blank_price ha (h.blank ho.size ht ha))
  by_cases hz : m.word = 0
  · exact (sub_le_sub (side_minimum s o) le_rfl).trans (ho.balance_pair e hz)
  · exact (sub_le_sub dep le_rfl).trans (ho.unbalanced hb hz)

/-! ## Changing caps -/

theorem NetGate.restrict {f : Gates b} (h : NetGate s f)
    (P : D → Prop) [DecidablePred P] :
    NetGate s (fun d m => if P d then f d m else 0) where
  cellwise d hd := (LiftsOn.const _).if_then_else (h.cellwise d hd) (.const _)
  price d m := by
    split
    · exact h.price d m
    · exact .zero
  mask hd hm hn := by
    split at hn
    · exact h.mask hd hm hn
    · contradiction

theorem tail_price [GenericTheory] (h : Voyage s 0 T)
    {f : Gates b} (hf : NetGate s f)
    {k} (hn : s.m.v 233 ≤ k) (hk : k ≤ s.shelves)
    (i) {p : Path b} (hp : p.Allowed s) :
    Price (tolerance s) (T.tally s.shelves f i p - T.tally k f i p) := by
  let g : Gates b := fun d m => if d.size ≤ k then f d m else 0
  have hg : NetGate s g := hf.restrict _
  have he : T.tally s.shelves g i p = T.tally k f i p := by
    unfold Tree.tally
    rw [settle_cut hk (h.cellwise hk (hg.cells hk) i hp)]
    · refine settle_congr (fun d hd m _ => ?_)
      rw [show g d m = f d m from ite_eq_left hd]
    · intro d hd m hm bad
      by_cases ne : g d m = 0
      · rw [ne, zero_mul]
      have hl : d.size ≤ k := of_not_not fun n => ne (ite_eq_right n)
      suffices hr : T.read d m (i - b.cue m) p = 0 by rw [hr, mul_zero]
      by_contra nr
      obtain ⟨o, ho⟩ := h.support hd hp nr (hg.mask hd hm ne).2

      exact (ho.count.card_le.trans hl).not_gt (bad.resolve_left hl.not_gt)
  rw [← he, ← Pi.sub_apply, ← Pi.sub_apply, ← T.tally_sub]
  refine h.price le_rfl (hf.sub hg) hp ?_
  intro o d m _ _ _ ne _
  have hl : k ≤ d.size := le_of_not_ge fun h =>
    ne (sub_eq_zero.mpr (ite_eq_left h).symm)
  rw [Pi.zero_apply, add_zero]
  exact le_trans (by stamp_price s.weight_pos) (score_of_size s (hn.trans hl))

/-! ## Removing direct terms -/

variable [BookTheory] [GenericTheory]

private theorem isolated (h : Routes s T) {k} (hk : k ≤ s.shelves)
    {d} (ha : ¬ Afloat d) (hd : d.size ≤ k) (hs : d.grade .shift = 0)
    [DecidableEq D] (i) {p : Path b} (hp : p.Allowed s) :
    T.tally k (fun d' m => if d' = d then b.neutralMask d' m else 0) i p =
      T.read d 0 i p := by
  have hb := h.book.toStructural
  have hz := hb.decoding.pure_of_word_zero (m := 0) (by simp) rfl
  unfold Tree.tally
  rw [settle_single hd (m := 0) (by simp)]
  · dsimp only
    rw [ite_eq_left rfl, Book.neutralMask, ite_eq_left ⟨hs, hz⟩, one_mul, hb.decoding.cue_pure hz, sub_zero]
  · intro d' hd' m hm ne
    dsimp only
    split
    next e =>
      subst d'
      by_contra nr
      obtain ⟨hn, ht⟩ := mul_ne_zero_iff.mp nr
      obtain ⟨o, ho⟩ := h.support (hd.trans hk) hp ht
        ((neutralGate hb).mask (hd.trans hk) (hm.trans hk) hn).2
      exact ne ⟨rfl, empty_ink ho.count ha⟩
    next => exact zero_mul _

theorem Routes.direct (h : Routes s T)
    {k} (hk : k ≤ s.shelves) (hk1 : 1 ≤ k) (i) {p : Path b} (hp : p.Allowed s) :
    T.tally k b.neutralMask i p =
      T.tally k (aft b) i p +
      T.read (Degree.ofToken .reset) 0 i p + T.read (Degree.ofToken .needle) 0 i p := by
  classical
  have nr : ¬ Afloat (Degree.ofToken .reset) := fun hh => hh.1 rfl
  have nn : ¬ Afloat (Degree.ofToken .needle) := fun hh => hh.2 rfl
  have ne : (Degree.ofToken .reset : D) ≠ Degree.ofToken .needle := by
    intro e
    have h0 : Degree.grade (Degree.ofToken .reset : D) .reset = 1 := by simp
    rw [e, Degree.grade_ofToken, MI.basis_ne (by decide)] at h0
    contradiction
  rw [← isolated h hk nr (by simpa [Degree.ofToken]) (by
      rw [Degree.grade_ofToken, MI.basis_ne (by decide)]) i hp,
    ← isolated h hk nn (by simpa [Degree.ofToken]) (by
      rw [Degree.grade_ofToken, MI.basis_ne (by decide)]) i hp]
  simp only [← Pi.add_apply, ← T.tally_add]
  refine settle_congr ?_
  intro d hd m hm
  dsimp only
  by_cases r : d = Degree.ofToken .reset
  · subst d
    rw [aft_zero nr, ite_eq_left rfl, ite_eq_right ne, zero_add, add_zero]
  by_cases n : d = Degree.ofToken .needle
  · subst d
    rw [aft_zero nn, ite_eq_right r, ite_eq_left rfl, zero_add, zero_add]
  · rw [aft, ite_eq_left (show Afloat d from ⟨r, n⟩), ite_eq_right r, ite_eq_right n, add_zero, add_zero]

end

/-! ## Products on lock words

For pricing the locks after division we also want matching lower
bounds for products of amplitudes, through an error price close to
zero even in F-units. Available since the per-wave taxes times
lock length are small. We include nominal and actual amounts.
-/

open ZoomCalc Pod Pod.Duty
open scoped FastAdd

variable [Zoom] {b : Book} {a : Album}

/-- Amplitude product with one factor per wave in the lock. -/
def principal (b : Book) (f : b.Wave → K) (k : b.Lock) : K :=
  ∏ i ∈ (b.lock k).support, f i

variable [Request] [Design] [Forecast] {s : Stage}

theorem principal_turn (ha : a.Priced s) (g : a.Game) (k) :
    turn a g k * principal a.toBook a.amp k = principal a.toBook g.amp k := by
  unfold principal turn
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => ha.fraction_mul g i)

theorem lifts_principal (hb : b.Structural s)
    {f} (hf : Lifts f) : Lifts (principal b f) :=
  hb.lifts_lock.word_support.fs_prod (f := fun _ i => f i) (LiftsOn.id.snd.post hf)

theorem support_prod {M : Type} [CommMonoid M] (hb : b.Structural s)
    (f : b.Wave → M) (k u) :
    ((b.dir k u).map (fun i => f i.2)).prod = ∏ i ∈ (b.lock k).support, f i := by
  have h : (b.dir k u).map Prod.snd = (b.lock k).support.val := by
    rw [← Word.map_ink_support _ (hb.lock_simple k)]
    rcases Int.units_eq_one_or u with rfl|rfl
    · rw [dir_pos]
    · rw [dir_neg, Ink.flip, Multiset.map_map]; rfl

  change _ = ((b.lock k).support.val.map f).prod
  rw [← h, Multiset.map_map]
  rfl

theorem dir_charge [BookTheory] (hb : b.Structural s) (k : b.Lock) (u) :
    (b.dir k u).card * (3 * tax s) ≤ s.fy 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr
    ((dir_card k u).le.trans (hb.decoding.lock_len k).2))
    (mul_nonneg (by norm_num) (tax_pos s).le))
  stamp_price s.weight_pos

private theorem amount_band (ha : a.Priced s) (m : Ink a.Wave) :
    let q := score s (waves a.toBook m)
    let x := (m.map fun i => a.amp i.2).prod
    Price q x ∧ Low (q + m.card * (3 * tax s)) x := by
  dsimp only
  induction m using Multiset.induction with
  | empty => simp only [waves_zero, score_zero, Multiset.card_zero, Nat.cast_zero, zero_mul, zero_add,
      Multiset.map_zero, Multiset.prod_zero]; exact ⟨.one, ExactPrice.one.low⟩
  | cons i m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ← Multiset.singleton_add,
      waves_add, waves_singleton, score_add, score_one, salary]
    obtain ⟨hp, hl⟩ := ha.amp_band i.2
    refine ⟨(hp.mono ?_).mul ih.1, (hl.mul ih.2).mono ?_⟩
    · stamp_calc s.weight_pos [(gross_near s (a.weight i.2)).1]
    · rw [Nat.cast_add, Nat.cast_one, add_mul]
      show _ ≤ _
      stamp_calc s.weight_pos [(gross_near s (a.weight i.2)).2]

theorem price_principal [BookTheory] (ha : a.Valid s) (k : a.Lock) :
    Price (deposit s (a.lockTeam k).side - s.fy 1)
      (principal a.toBook a.amp k) := by
  have hc := (amount_band ha.toPriced (a.dir k 1)).1
  rw [support_prod ha.toStructural] at hc
  exact hc.mono (score_dir ha.toStructural k 1).1

theorem low_actual [BookTheory] (ha : a.Valid s)
    {g : a.Game} (hg : a.Admissible s none g) (k : a.Lock) (u) :
    Low (score s (waves a.toBook (a.dir k u)) + s.fy 1)
      (principal a.toBook g.amp k) := by
  rw [← principal_turn ha.toPriced g k]
  have hc := (amount_band ha.toPriced (a.dir k u)).2
  rw [support_prod ha.toStructural] at hc
  have hb := hc.mono (add_le_add le_rfl (dir_charge ha.toStructural k u))
  simpa only [zero_add, principal] using (turn_unit hg k).low.mul hb

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Cabin

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RigNPolygonScore

/-!
# Walks in a scaffold

A discrete part of Nc1 and Nf4. A set of encounters with times, satisfying
the rule for successive encounters, determines an interval of the lifted
graph. In particular tick order agrees with time order, the tick determines
the encounter, and consecutive encounters determine the short step.

Add the barrier ruling out a cycle block between path steps. Then

* at most one path is used;
* cofinal tails follow cycles;
* if a trace runs both ways indefinitely, either it's one cycle or it
  traverses a link path between its two cycles.

The lemmas track reachability in one-sided traces too; this is useful
for Isolation T.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Gates

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Code Hb

/-- Data of encounters. -/
structure Trace where
  visits : Tick → Prop
  time : Tick → ℝ

namespace Trace

variable (tr : Trace)

def Past : Prop := ∀ t, ∃ k, tr.visits k ∧ tr.time k < t
def Future : Prop := ∀ t, ∃ k, tr.visits k ∧ t < tr.time k

/-- Clear interval (open). -/
def Clear (t u : ℝ) := ∀ k, tr.visits k → tr.time k ∉ Ioo t u

structure Pair (k l : Tick) : Prop where
  fst : tr.visits k
  snd : tr.visits l
  lt : tr.time k < tr.time l
  clear : tr.Clear (tr.time k) (tr.time l)

structure Rule (s : Score) : Prop where
  good : s.Good
  spot {k} : tr.visits k → s.Spot k
  separation : ∃ δ > 0, ∀ ⦃k l⦄, tr.visits k → tr.visits l → k ≠ l →
    δ ≤ |tr.time l - tr.time k|
  step {k l} : tr.Pair k l → s.Adj k l

structure Hit (s : Score) (k : Tick) : Prop where
  step : s.Step k
  start : tr.visits (s.place k)
  finish : tr.visits (s.place k.succ)

/-- No cycle block with path steps attached at both ends. -/
def Barrier (s : Score) : Prop :=
  ∀ (k l : Tick) (j : Node), tr.Hit s k → tr.Hit s l → ¬k.row.Cycle → ¬l.row.Cycle →
    k.i + 1 < l.i →
    (∀ i ∈ Ioo k.i l.i, tr.Hit s ⟨.cy j, i⟩) → False

/-! ## Times and tick order -/

namespace Rule

variable {tr} {s : Score} (h : tr.Rule s) {k l : Tick}
include h

lemma time_inj (hk : tr.visits k) (hl : tr.visits l) (he : tr.time k = tr.time l) : k = l := by
  by_contra hn
  obtain ⟨δ, hδ, hs⟩ := h.separation
  have := hs hk hl hn
  rw [he, sub_self, abs_zero] at this
  exact hδ.not_ge this

omit h in
private lemma min_aux {f : Tick → ℝ} {δ : ℝ} (hd : 0 < δ)
    (hs : ∀ ⦃k l⦄, tr.visits k → tr.visits l → f k < f l → δ ≤ f l - f k)
    (p : Tick → Prop)
    (hb : ∃ b, ∀ k, tr.visits k → p k → b ≤ f k) (hne : ∃ k, tr.visits k ∧ p k) :
    ∃ k, tr.visits k ∧ p k ∧ ∀ l, tr.visits l → p l → f k ≤ f l := by
  let U := f '' {k | tr.visits k ∧ p k}
  have hb' : BddBelow U := by
    obtain ⟨b, hb⟩ := hb
    exact ⟨b, by rintro _ ⟨k, ⟨hk, hp⟩, rfl⟩; exact hb k hk hp⟩
  have hn : U.Nonempty := Set.Nonempty.image f hne
  obtain ⟨_, ⟨k, ⟨hk, hp⟩, rfl⟩, ht⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right _ hd)
  refine ⟨k, hk, hp, fun l hl hpl => le_of_not_gt fun hlt => ?_⟩
  have he : sInf U ≤ f l := csInf_le hb' ⟨l, ⟨hl, hpl⟩, rfl⟩
  linarith only [hs hl hk hlt, he, ht]

private lemma minimum (p : Tick → Prop)
    (hb : ∃ b, ∀ k, tr.visits k → p k → b ≤ tr.time k) (hne : ∃ k, tr.visits k ∧ p k) :
    ∃ k, tr.visits k ∧ p k ∧ ∀ l, tr.visits l → p l → tr.time k ≤ tr.time l := by
  obtain ⟨δ, hd, hs⟩ := h.separation
  refine min_aux hd ?_ p hb hne
  intro k l hk hl hlt
  have := hs hk hl (ne_of_apply_ne _ hlt.ne)
  rwa [abs_of_pos (sub_pos.mpr hlt)] at this

private lemma maximum (p : Tick → Prop)
    (hb : ∃ b, ∀ k, tr.visits k → p k → tr.time k ≤ b) (hne : ∃ k, tr.visits k ∧ p k) :
    ∃ k, tr.visits k ∧ p k ∧ ∀ l, tr.visits l → p l → tr.time l ≤ tr.time k := by
  obtain ⟨δ, hd, hs⟩ := h.separation
  obtain ⟨b, hb⟩ := hb
  have hs' : ∀ ⦃k l⦄, tr.visits k → tr.visits l → -tr.time k < -tr.time l →
      δ ≤ -tr.time l - -tr.time k := by
    intro k l hk hl hlt
    rw [neg_lt_neg_iff] at hlt
    have := hs hl hk (ne_of_apply_ne _ hlt.ne)
    rw [abs_of_pos (sub_pos.mpr hlt)] at this
    rwa [neg_sub_neg]
  obtain ⟨k, hk, hp, hm⟩ := min_aux (f := fun k => -tr.time k) hd hs' p
    ⟨-b, fun l hl hp => neg_le_neg (hb l hl hp)⟩ hne
  exact ⟨k, hk, hp, fun l hl hp => neg_le_neg_iff.mp (hm l hl hp)⟩

lemma prev_pair (hk : tr.visits k) (he : ∃ l, tr.visits l ∧ tr.time l < tr.time k) :
    ∃ l, tr.Pair l k := by
  obtain ⟨l, hl, hp, hm⟩ := h.maximum (fun l => tr.time l < tr.time k)
    ⟨_, fun _ _ hp => hp.le⟩ he
  exact ⟨l, hl, hk, hp, fun x hx hi => hi.1.not_ge (hm x hx hi.2)⟩

lemma next_pair (hk : tr.visits k) (he : ∃ l, tr.visits l ∧ tr.time k < tr.time l) :
    ∃ l, tr.Pair k l := by
  obtain ⟨l, hl, hp, hm⟩ := h.minimum (fun l => tr.time k < tr.time l)
    ⟨_, fun _ _ hp => hp.le⟩ he
  exact ⟨l, hk, hl, hp, fun x hx hi => hi.2.not_ge (hm x hx hi.1)⟩

lemma past_bound (hp : tr.Past) (t : ℝ) :
    ∃ k, tr.visits k ∧ tr.time k < t ∧ tr.Clear (tr.time k) t := by
  obtain ⟨k, hk, ht, hm⟩ := h.maximum (fun k => tr.time k < t)
    ⟨_, fun _ _ ht => ht.le⟩ (hp t)
  exact ⟨k, hk, ht, fun x hx hi => hi.1.not_ge (hm x hx hi.2)⟩

lemma future_bound (hf : tr.Future) (t : ℝ) :
    ∃ k, tr.visits k ∧ t < tr.time k ∧ tr.Clear t (tr.time k) := by
  obtain ⟨k, hk, ht, hm⟩ := h.minimum _ ⟨_, fun _ _ ht => ht.le⟩ (hf t)
  exact ⟨k, hk, ht, fun x hx hi => hi.2.not_ge (hm x hx hi.1)⟩

lemma index_pair (he : tr.Pair k l) : l.i = k.i + 1 := by
  obtain ⟨_, _, rfl, rfl⟩ := h.step he
  rfl

private lemma strict (hk : tr.visits k) (hl : tr.visits l) (ht : tr.time k < tr.time l) :
    k.i < l.i := by
  by_contra! hc
  obtain ⟨x, hx, ⟨htx, hcx⟩, hm⟩ := h.minimum
    (fun x => tr.time k < tr.time x ∧ x.i ≤ k.i)
    ⟨_, fun _ _ hh => hh.1.le⟩ ⟨l, hl, ht, hc⟩
  obtain ⟨y, he⟩ := h.prev_pair hx ⟨k, hk, htx⟩
  rw [h.index_pair he] at hcx
  rcases lt_trichotomy (tr.time k) (tr.time y) with hy | (hy | hy)
  · exact he.lt.not_ge (hm y he.fst ⟨hy, by omega⟩)
  · cases h.time_inj hk he.fst hy
    omega
  · exact he.clear k hk ⟨hy, htx⟩

lemma index_inj (hk : tr.visits k) (hl : tr.visits l) (he : k.i = l.i) : k = l := by
  rcases lt_trichotomy (tr.time k) (tr.time l) with ht | (ht | ht)
  · exact ((h.strict hk hl ht).ne he).elim
  · exact h.time_inj hk hl ht
  · exact ((h.strict hl hk ht).ne he.symm).elim

lemma earlier (hk : tr.visits k) (hl : tr.visits l) :
    tr.time k < tr.time l ↔ k.i < l.i := by
  refine ⟨h.strict hk hl, fun hi => ?_⟩
  rcases lt_trichotomy (tr.time k) (tr.time l) with ht | (ht | ht)
  · exact ht
  · cases h.time_inj hk hl ht
    exact (lt_irrefl _ hi).elim
  · exact (hi.not_gt (h.strict hl hk ht)).elim

lemma hit_of_pair (he : tr.Pair k l) :
    ∃ i, tr.Hit s i ∧ s.place i = k ∧ s.place i.succ = l := by
  obtain ⟨i, hi, rfl, rfl⟩ := h.step he
  exact ⟨i, ⟨hi, he.fst, he.snd⟩, rfl, rfl⟩

lemma pair (hk : tr.Hit s k) : tr.Pair (s.place k) (s.place k.succ) := by
  refine ⟨hk.start, hk.finish, (h.earlier hk.start hk.finish).mpr ?_, ?_⟩
  · rw [s.place_i, s.place_i, Tick.succ_i]
    omega
  intro x hx hi
  have a := h.strict hk.start hx hi.1
  have b := h.strict hx hk.finish hi.2
  rw [s.place_i] at a b
  rw [Tick.succ_i] at b
  omega

lemma hit_inj (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i = l.i) : k = l :=
  h.good.leg_inj (h.index_inj hk.start hl.start he)
    (h.index_inj hk.finish hl.finish (congrArg (· + 1) he))

lemma join (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i + 1 = l.i) :
    s.place k.succ = s.place l :=
  h.index_inj hk.finish hl.start he

lemma prev (hp : tr.Past) (hk : tr.visits k) :
    ∃ l, tr.Hit s l ∧ s.place l.succ = k := by
  obtain ⟨_, he⟩ := h.prev_pair hk (hp _)
  obtain ⟨l, hl, -, h₂⟩ := h.hit_of_pair he
  exact ⟨l, hl, h₂⟩

lemma next (hf : tr.Future) (hk : tr.visits k) :
    ∃ l, tr.Hit s l ∧ s.place l = k := by
  obtain ⟨_, he⟩ := h.next_pair hk (hf _)
  obtain ⟨l, hl, h₁, -⟩ := h.hit_of_pair he
  exact ⟨l, hl, h₁⟩

lemma step_before (hp : tr.Past) (t : ℝ) (hk : tr.visits k) (ht : t ≤ tr.time k) :
    ∃ l, tr.Hit s l ∧ tr.time (s.place l) < t ∧ t ≤ tr.time (s.place l.succ) := by
  obtain ⟨a, ha, hta, hc⟩ := h.past_bound hp t
  obtain ⟨_, he⟩ := h.next_pair ha ⟨k, hk, hta.trans_le ht⟩
  obtain ⟨l, hl, rfl, -⟩ := h.hit_of_pair he
  exact ⟨l, hl, hta, le_of_not_gt fun ht' => hc _ hl.finish ⟨(h.pair hl).lt, ht'⟩⟩

lemma step_after (hf : tr.Future) (t : ℝ) (hk : tr.visits k) (ht : tr.time k ≤ t) :
    ∃ l, tr.Hit s l ∧ tr.time (s.place l) ≤ t ∧ t < tr.time (s.place l.succ) := by
  obtain ⟨a, ha, hta, hc⟩ := h.future_bound hf t
  obtain ⟨_, he⟩ := h.prev_pair ha ⟨k, hk, ht.trans_lt hta⟩
  obtain ⟨l, hl, -, rfl⟩ := h.hit_of_pair he
  exact ⟨l, hl, le_of_not_gt (fun ht' => hc _ hl.start ⟨ht', (h.pair hl).lt⟩), hta⟩

lemma step_at (hp : tr.Past) (hf : tr.Future) (t : ℝ) :
    ∃ l, tr.Hit s l ∧ tr.time (s.place l) < t ∧ t ≤ tr.time (s.place l.succ) := by
  obtain ⟨_, hk, ht⟩ := hf t
  exact h.step_before hp t hk ht.le

lemma hit_induction (p : Tick → Prop) (hk : tr.Hit s k) (pk : p k)
    (step : ∀ ⦃a b⦄, tr.Hit s a → tr.Hit s b → k.i ≤ a.i → a.i + 1 = b.i → p a → p b)
    (hl : tr.Hit s l) (he : k.i ≤ l.i) : p l := by
  suffices ∀ i ≥ k.i, ∀ x, tr.Hit s x → x.i = i → p x from this _ he _ hl rfl
  apply Int.leInduction
  · intro x hx hi
    exact (h.hit_inj hk hx hi.symm) ▸ pk
  intro i hi ih x hx hx'
  have ht : tr.time (s.place k) < tr.time (s.place x) :=
    (h.earlier hk.start hx.start).mpr (by rw [s.place_i, s.place_i]; omega)
  obtain ⟨_, he⟩ := h.prev_pair hx.start ⟨_, hk.start, ht⟩
  obtain ⟨a, ha, -, hx''⟩ := h.hit_of_pair he
  have ha' : a.i + 1 = x.i := congrArg Tick.i hx''
  exact step ha hx (by omega) ha' (ih a ha (by omega))

lemma cover_past (hp : tr.Past) (hk : tr.Hit s k) (i : ℤ) (hi : i ≤ k.i) :
    ∃ l, tr.Hit s l ∧ l.i = i := by
  induction i, hi using Int.leInductionDown with
  | base => exact ⟨k, hk, rfl⟩
  | pred i _ ih =>
    obtain ⟨x, hx, hx'⟩ := ih
    obtain ⟨l, hl, he⟩ := h.prev hp hx.start
    have he' : l.i + 1 = x.i := congrArg Tick.i he
    exact ⟨l, hl, by omega⟩

lemma cover_future (hf : tr.Future) (hk : tr.Hit s k) (i : ℤ) (hi : k.i ≤ i) :
    ∃ l, tr.Hit s l ∧ l.i = i := by
  induction i, hi using Int.leInduction with
  | base => exact ⟨k, hk, rfl⟩
  | succ i _ ih =>
    obtain ⟨x, hx, hx'⟩ := ih
    obtain ⟨l, hl, he⟩ := h.next hf hx.finish
    have he' : l.i = x.i + 1 := congrArg Tick.i he
    exact ⟨l, hl, by omega⟩

/-! ## Local transitions of the row

At a fork the two traversals use the same cycle leg on one side;
you can stay on cycle or enter/exit the path. Orientation is fixed
by the socket.
-/

lemma crossing (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i + 1 = l.i) :
    k.row = l.row ∨ ∃ x ∈ s.c.sockets, ∃ z : ℤ,
     (k.row = .cy (x.bridge s.c) ∧ l.row = .path x.cord z ∧ x.side = .unstable) ∨
     (k.row = .path x.cord z ∧ l.row = .cy (x.bridge s.c) ∧ x.side = .stable) := by
  obtain ⟨hc, hi, ho⟩ := h.good.turn_step hk.step hl.step (h.join hk hl he)
  generalize s.turn k l = c at hc hi ho
  rw [← hi, ← ho]
  rcases hc.cases with hspot | ⟨x, hx, z, rfl⟩
  · left; rw [hspot.incoming, hspot.outgoing]; rfl
  right
  rw [h.good.incoming_aperture, h.good.outgoing_aperture]
  refine ⟨x, hx, z, ?_⟩
  cases x.side with
  | unstable => exact .inl ⟨rfl, rfl, rfl⟩
  | stable => exact .inr ⟨rfl, rfl, rfl⟩

lemma same (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i + 1 = l.i)
    (hc : k.row.Cycle ↔ l.row.Cycle) : k.row = l.row := by
  rcases h.crossing hk hl he with he | ⟨_, -, _, h⟩
  · exact he
  rcases h with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> simp [e1, e2] at hc

/-! ## Barrier and uniqueness of path row -/

omit h in
private lemma cy {r : Row} (hc : r.Cycle) : ∃ j, r = .cy j := by
  cases r with
  | cy => exact ⟨_, rfl⟩
  | path => exact hc.elim

omit h in
private lemma hitAs {j : Node} (hk : tr.Hit s k) (he : k.row = .cy j) :
    tr.Hit s ⟨.cy j, k.i⟩ :=
  (show k = ⟨.cy j, k.i⟩ from Tick.ext he rfl) ▸ hk

private lemma path_forward (hb : tr.Barrier s) (hk : tr.Hit s k) (hl : tr.Hit s l)
    (ck : ¬k.row.Cycle) (cl : ¬l.row.Cycle) (he : k.i ≤ l.i) : l.row = k.row := by
  -- Leaving the path would give a cycle block which can never end.
  let p (m : Tick) := m.row = k.row ∨
    ∃ j n, m.row = .cy j ∧ tr.Hit s n ∧ ¬n.row.Cycle ∧ n.i < m.i ∧
      ∀ i ∈ Ioc n.i m.i, tr.Hit s ⟨.cy j, i⟩
  suffices p l by
    rcases this with h | ⟨_, _, he, -⟩
    · exact h
    rw [he] at cl
    exact (cl trivial).elim
  refine h.hit_induction p hk (.inl rfl) ?_ hl he
  intro a b ha hb' _ e ih
  rcases ih with heq | ⟨j, n, ea, hn, cn, hna, block⟩
  · have ca : ¬a.row.Cycle := heq.symm ▸ ck
    by_cases cb : b.row.Cycle
    · obtain ⟨j, eb⟩ := cy cb
      refine .inr ⟨j, a, eb, ha, ca, by omega, ?_⟩
      rintro i ⟨hl, hr⟩
      have : i = b.i := by omega
      rw [this]
      exact hitAs hb' eb
    · exact .inl ((h.same ha hb' e (iff_of_false ca cb)).symm.trans heq)
  · have cb : b.row.Cycle := by
      by_contra cb
      refine hb n b j hn hb' cn cb (by omega) ?_
      rintro i ⟨hl, hr⟩
      exact block i ⟨hl, by omega⟩
    have ca : a.row.Cycle := ea.symm ▸ trivial
    have eb := (h.same ha hb' e (iff_of_true ca cb)).symm.trans ea
    refine .inr ⟨j, n, eb, hn, cn, by omega, ?_⟩
    rintro i ⟨hl, hr⟩
    rcases hr.lt_or_eq with hr | rfl
    · exact block i ⟨hl, by omega⟩
    exact hitAs hb' eb

lemma path_unique (hb : tr.Barrier s) (hk : tr.Hit s k) (hl : tr.Hit s l)
    (ck : ¬k.row.Cycle) (cl : ¬l.row.Cycle) : k.row = l.row := by
  rcases le_total k.i l.i with he | he
  · exact (h.path_forward hb hk hl ck cl he).symm
  · exact h.path_forward hb hl hk cl ck he

lemma cycle_between (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i ≤ l.i)
    (hc : ∀ n, tr.Hit s n → n.i ∈ Icc k.i l.i → n.row.Cycle) :
    k.row = l.row := by
  let p (m : Tick) := m.i ≤ l.i → k.row = m.row
  refine h.hit_induction p hk (fun _ => rfl) ?_ hl he le_rfl
  intro a b ha hb hka e ih hbl
  have hal : a.i ≤ l.i := by omega
  exact (ih hal).trans (h.same ha hb e (iff_of_true
    (hc a ha ⟨hka, hal⟩) (hc b hb ⟨by omega, hbl⟩)))

lemma no_path_same (hc : ∀ k, tr.Hit s k → k.row.Cycle)
    (hk : tr.Hit s k) (hl : tr.Hit s l) : k.row = l.row := by
  rcases le_total k.i l.i with he | he
  · exact h.cycle_between hk hl he fun _ hn _ => hc _ hn
  · exact (h.cycle_between hl hk he fun _ hn _ => hc _ hn).symm

/-! ## How path steps attach to infinite tails

In a trace with a path step, there is a first and a last path step (the
path row is unique and lies in a finite tick interval). If the trace
extends indefinitely in a direction, the remaining steps are cycles,
and the switch must be at the corresponding socket. In particular
infinite tails are cycles and two-sided infinite traces use only trunks.
-/

variable {p : Cord} {z i : ℤ}

lemma entrance (hb : tr.Barrier s) (hpast : tr.Past)
    (hi : tr.Hit s ⟨.path p z, i⟩) :
    ∃ x, p.low = some x ∧
      ∃ a, tr.Hit s ⟨.path p z, a⟩ ∧
        ∀ d < a, tr.Hit s ⟨.cy (x.bridge s.c), d⟩ := by
  let P : ℤ → Prop := fun a => tr.Hit s ⟨.path p z, a⟩
  obtain ⟨a, ha, least⟩ := Int.exists_least_of_bdd (P := P)
    ⟨_, fun _ h => h.step.2.1⟩ ⟨i, hi⟩
  have cycles (l : Tick) (hl : tr.Hit s l) (hla : l.i < a) : l.row.Cycle := by
    by_contra cl
    have : l.row = .path p z := h.path_unique hb hl hi cl id
    exact hla.not_ge (least l.i (by change tr.Hit s _; rw [← this]; exact hl))
  obtain ⟨k, hk, ek⟩ := h.cover_past hpast ha (a - 1) (show a - 1 ≤ a by omega)
  have ck := cycles k hk (by omega)
  rcases h.crossing hk ha (show k.i + 1 = a by omega) with same | ⟨x, -, _, ha' | ha'⟩
  · rw [same] at ck
    exact ck.elim
  · obtain ⟨rk, ra, hx⟩ := ha'
    refine ⟨x, Cord.low_eq_some.mpr ⟨(Row.path.inj ra).1.symm, hx⟩, a, ha, ?_⟩
    intro d hd
    obtain ⟨l, hl, rfl⟩ := h.cover_past hpast hk d (by omega)
    have e : l.row = k.row := by
      refine h.cycle_between hl hk (by omega) ?_
      rintro n hn ⟨-, hnk⟩
      exact cycles n hn (by omega)
    exact hitAs hl (e.trans rk)
  · cases ha'.2.1

lemma departure (hb : tr.Barrier s) (hfuture : tr.Future)
    (hi : tr.Hit s ⟨.path p z, i⟩) :
    ∃ x, p.high = some x ∧
      ∃ a, tr.Hit s ⟨.path p z, a⟩ ∧
        ∀ d > a, tr.Hit s ⟨.cy (x.bridge s.c), d⟩ := by
  let P : ℤ → Prop := fun a => tr.Hit s ⟨.path p z, a⟩
  obtain ⟨a, ha, greatest⟩ := Int.exists_greatest_of_bdd (P := P)
    ⟨_, fun _ h => h.step.2.2.le⟩ ⟨i, hi⟩
  have cycles (l : Tick) (hl : tr.Hit s l) (hla : l.i > a) : l.row.Cycle := by
    by_contra cl
    have : l.row = .path p z := h.path_unique hb hl hi cl id
    exact hla.not_ge (greatest l.i (by change tr.Hit s _; rw [← this]; exact hl))
  obtain ⟨k, hk, ek⟩ := h.cover_future hfuture ha (a + 1) (show a + 1 ≥ a by omega)
  have ck := cycles k hk (by omega)
  rcases h.crossing ha hk (show a + 1 = k.i by omega) with same | ⟨x, -, _, ha' | ha'⟩
  · rw [← same] at ck
    exact ck.elim
  · cases ha'.1
  · obtain ⟨ra, rk, hx⟩ := ha'
    refine ⟨x, Cord.high_eq_some.mpr ⟨(Row.path.inj ra).1.symm, hx⟩, a, ha, ?_⟩
    intro d hd
    obtain ⟨l, hl, rfl⟩ := h.cover_future hfuture hk d (by omega)
    have e : k.row = l.row := by
      refine h.cycle_between hk hl (by omega) ?_
      rintro n hn ⟨hkn, -⟩
      exact cycles n hn (by omega)
    exact hitAs hl (e.symm.trans rk)

lemma past_cycle (hb : tr.Barrier s) (hp : tr.Past) :
    ∃ j ∈ s.c.nodes, ∃ a, ∀ i ≤ a, tr.Hit s ⟨.cy j, i⟩ := by
  suffices ∃ j a, ∀ i ≤ a, tr.Hit s ⟨.cy j, i⟩ by
    obtain ⟨j, a, ha⟩ := this
    exact ⟨j, (ha _ le_rfl).step, a, ha⟩
  by_cases hc : ∀ k, tr.Hit s k → k.row.Cycle
  · obtain ⟨_, hv, -⟩ := hp 0
    obtain ⟨k, hk, -⟩ := h.prev hp hv
    obtain ⟨j, hj⟩ := cy (hc k hk)
    refine ⟨j, k.i, fun i hi => ?_⟩
    obtain ⟨l, hl, rfl⟩ := h.cover_past hp hk i hi
    exact hitAs hl ((h.no_path_same hc hl hk).trans hj)
  · push Not at hc
    obtain ⟨⟨_ | _, i⟩, hi, ci⟩ := hc
    · exact (ci trivial).elim
    obtain ⟨x, -, a, -, ha⟩ := h.entrance hb hp hi
    exact ⟨_, a - 1, fun i hi => ha i (by omega)⟩

lemma future_cycle (hb : tr.Barrier s) (hf : tr.Future) :
    ∃ j ∈ s.c.nodes, ∃ a, ∀ i ≥ a, tr.Hit s ⟨.cy j, i⟩ := by
  suffices ∃ j a, ∀ i ≥ a, tr.Hit s ⟨.cy j, i⟩ by
    obtain ⟨j, a, ha⟩ := this
    exact ⟨j, (ha _ le_rfl).step, a, ha⟩
  by_cases hc : ∀ k, tr.Hit s k → k.row.Cycle
  · obtain ⟨_, hv, -⟩ := hf 0
    obtain ⟨k, hk, -⟩ := h.next hf hv
    obtain ⟨j, hj⟩ := cy (hc k hk)
    refine ⟨j, k.i, fun i hi => ?_⟩
    obtain ⟨l, hl, rfl⟩ := h.cover_future hf hk i hi
    exact hitAs hl ((h.no_path_same hc hl hk).trans hj)
  · push Not at hc
    obtain ⟨⟨_ | _, i⟩, hi, ci⟩ := hc
    · exact (ci trivial).elim
    obtain ⟨x, -, a, -, ha⟩ := h.departure hb hf hi
    exact ⟨_, a + 1, fun i hi => ha i (by omega)⟩

lemma trunk (hb : tr.Barrier s) (hp : tr.Past) (hf : tr.Future)
    (hk : tr.Hit s k) : k.row.Trunk := by
  rcases k with ⟨_ | ⟨(_ | _) | _, _⟩, _⟩
  · trivial
  · obtain ⟨_, he, -⟩ := h.departure hb hf hk
    contradiction
  · obtain ⟨_, he, -⟩ := h.entrance hb hp hk
    contradiction
  · trivial

lemma two_sided (hb : tr.Barrier s) (hp : tr.Past) (hf : tr.Future) :
    (∃ j ∈ s.c.nodes, ∀ i, tr.Hit s ⟨.cy j, i⟩) ∨
      ∃ e ∈ s.c.links, ∃ z a b,
        tr.Hit s ⟨.path (.link e) z, a⟩ ∧ tr.Hit s ⟨.path (.link e) z, b⟩ ∧
        (∀ i < a, tr.Hit s ⟨.cy e.src, i⟩) ∧
        (∀ i > b, tr.Hit s ⟨.cy e.dst, i⟩) := by
  by_cases hc : ∀ k, tr.Hit s k → k.row.Cycle
  · obtain ⟨j, hj, a, ha⟩ := h.past_cycle hb hp
    refine .inl ⟨j, hj, fun i => ?_⟩
    rcases le_total i a with hi | hi
    · exact ha _ hi
    obtain ⟨l, hl, rfl⟩ := h.cover_future hf (ha _ le_rfl) i hi
    exact hitAs hl (h.no_path_same hc hl (ha _ le_rfl))
  · push Not at hc
    obtain ⟨⟨_ | ⟨_ | e, z⟩, i⟩, hi, ci⟩ := hc
    · exact (ci trivial).elim
    · exact (h.trunk hb hp hf hi).elim
    obtain ⟨x, hx, a, ha, hsrc⟩ := h.entrance hb hp hi
    obtain ⟨y, hy, b, hb, hdst⟩ := h.departure hb hf hi
    cases hx
    cases hy
    exact .inr ⟨e, s.c.link_mem_cords.mp hi.step.1, z, a, b, ha, hb, hsrc, hdst⟩

end Rule
end Trace

/-! ## Reachability -/

def near (c : Circuit) : Row → Node
  | .cy j => j
  | .path (.arm a) _ => a.bridge c
  | .path (.link e) _ => e.src

def far (c : Circuit) : Row → Node
  | .cy j => j
  | .path (.arm a) _ => a.bridge c
  | .path (.link e) _ => e.dst

/-- Bridge labels used by a row. -/
def Support (c : Circuit) (r : Row) (j : Node) :=
  j = near c r ∨ j = far c r

lemma support_cy (c : Circuit) (j k) :
    Support c (.cy j) k ↔ k = j := iff_of_eq (or_self _)

lemma support_arm (c : Circuit) (a z k) :
    Support c (.path (.arm a) z) k ↔ k = a.bridge c := iff_of_eq (or_self _)

lemma support_link (c : Circuit) (e z k) :
    Support c (.path (.link e) z) k ↔ k = e.src ∨ k = e.dst := .rfl

lemma spans {s : Score} (hs : s.Good) {k : Tick} (hk : s.Step k) :
    s.c.Reaches (near s.c k.row) (far s.c k.row) := by
  rcases k with ⟨_ | ⟨_ | _, _⟩, _⟩
  · exact s.c.reaches_refl hk
  · exact s.c.reaches_refl (hs.valid.arm_bridge (s.c.arm_mem_cords.mp hk.1))
  · exact (s.c.reaches_link (s.c.link_mem_cords.mp hk.1)).1

private lemma low {c : Circuit} {x : Socket} (hx : x.side = .unstable) (z : ℤ) :
    near c (.path x.cord z) = x.bridge c := by
  rcases x with _ | ⟨_, _ | _⟩
  · rfl
  · contradiction
  · rfl

private lemma high {c : Circuit} {x : Socket} (hx : x.side = .stable) (z : ℤ) :
    far c (.path x.cord z) = x.bridge c := by
  rcases x with _ | ⟨_, _ | _⟩
  · rfl
  · rfl
  · contradiction

namespace Trace.Rule

variable {tr : Trace} {s : Score} (h : tr.Rule s) {k l : Tick}
include h

private lemma joint (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i + 1 = l.i) :
    k.row = l.row ∨ far s.c k.row = near s.c l.row := by
  rcases h.crossing hk hl he with he | ⟨x, -, z, h | h⟩
  · exact .inl he
  · right
    rw [h.1, h.2.1, low h.2.2]
    rfl
  · right
    rw [h.1, h.2.1, high h.2.2]
    rfl

lemma advances (hk : tr.Hit s k) (hl : tr.Hit s l) (he : k.i ≤ l.i) :
    s.c.Reaches (near s.c k.row) (near s.c l.row) ∧
    s.c.Reaches (far s.c k.row) (far s.c l.row) := by
  let p (l : Tick) := s.c.Reaches (near s.c k.row) (near s.c l.row) ∧
    s.c.Reaches (far s.c k.row) (far s.c l.row)
  refine h.hit_induction p hk ?_ ?_ hl he
  · obtain ⟨h₁, h₂⟩ := (spans h.good hk.step).mem
    exact ⟨s.c.reaches_refl h₁, s.c.reaches_refl h₂⟩
  · intro a b ha hb _ e ih
    unfold p
    rcases h.joint ha hb e with same | he
    · rw [← same]; exact ih
    · refine ⟨ih.1.trans ?_, ih.2.trans ?_⟩
      · rw [← he]; exact spans h.good ha.step
      · rw [he]; exact spans h.good hb.step

lemma past_support {j k : Node} {a : ℤ} (ht : ∀ i ≤ a, tr.Hit s ⟨.cy j, i⟩)
    (hl : tr.Hit s l) (hk : Support s.c l.row k) : s.c.Reaches j k := by
  have hn : s.c.Reaches j (near s.c l.row) :=
    (h.advances (ht _ (min_le_left a l.i)) hl (min_le_right _ _)).1
  rcases hk with rfl | rfl
  · exact hn
  · exact hn.trans (spans h.good hl.step)

lemma future_support {j k : Node} {a : ℤ} (ht : ∀ i ≥ a, tr.Hit s ⟨.cy j, i⟩)
    (hl : tr.Hit s l) (hk : Support s.c l.row k) : s.c.Reaches k j := by
  have hf : s.c.Reaches (far s.c l.row) j :=
    (h.advances hl (ht _ (le_max_left a l.i)) (le_max_right _ _)).2
  rcases hk with rfl | rfl
  · exact (spans h.good hl.step).trans hf
  · exact hf

/-! ## Terminal encounters -/

variable {z : ℤ}

omit h in
private lemma terminal_of_place {a : Arm} (he : s.place k = s.terminal a z) :
    k = s.terminal a z := by
  cases hx : s.socket k with
  | none => rwa [Score.place_of_socket_none hx] at he
  | some x =>
    rw [Score.place_of_socket_some hx] at he
    have := congrArg Tick.row he
    contradiction

lemma last {a : Terminal} (ha : tr.visits (s.terminal (.into a) z))
    (hk : tr.visits k) :
    tr.time k ≤ tr.time (s.terminal (.into a) z) := by
  by_contra! hc
  obtain ⟨_, he⟩ := h.next_pair ha ⟨k, hk, hc⟩
  obtain ⟨l, hl, he, -⟩ := h.hit_of_pair he
  have : l = s.armLeg (.into a) z := terminal_of_place he
  exact s.not_step_armLeg _ _ (this ▸ hl.step)

lemma first {g : Gate} (hg : tr.visits (s.terminal (.away g) z))
    (hk : tr.visits k) :
    tr.time (s.terminal (.away g) z) ≤ tr.time k := by
  by_contra! hc
  obtain ⟨_, he⟩ := h.prev_pair hg ⟨k, hk, hc⟩
  obtain ⟨l, hl, -, he⟩ := h.hit_of_pair he
  have : l = s.armLeg (.away g) z := by
    rw [← Tick.pred_succ l, terminal_of_place he, ← s.succ_armLeg_away, Tick.pred_succ]
  exact s.not_step_armLeg _ _ (this ▸ hl.step)

end Trace.Rule

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Gates

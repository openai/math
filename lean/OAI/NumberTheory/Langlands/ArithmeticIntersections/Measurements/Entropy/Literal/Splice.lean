module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Debt

/-!
# Budget splitting, given the graft lemma

As in the proof of `measurements:K:splitbudget`:
to keep the budget under control, graft with an extractor for
one of the outputs, then recurse with one fewer output to manage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Thin Desk
open scoped Classical

set_option autoImplicit false

variable {lens : Unit} [Observer lens] [VerticalSystem] {V : Venue} {special : File V → Prop}

/-! ## Descendants -/

namespace Bundle

variable {a b c : Bundle V}
  {r : Route a.file.A.C a.file.L b.file.A.C b.file.L}
  {s : Route b.file.A.C b.file.L c.file.A.C c.file.L}

/-- Slot embedding; the new port's displacement relative to the routed port
uses only scales later than the whole copy. -/
structure Embeds (a b : Bundle V)
    (r : Route a.file.A.C a.file.L b.file.A.C b.file.L) : Prop where
  inj : Function.Injective r.slot
  strict : ∀ i j, a.file.A.lt i j → b.file.A.lt (r.slot i) (r.slot j)
  late : ∀ σ τ, (∀ j, (∀ i, b.file.A.lt (r.slot i) j) → σ j = τ j) →
    (b.port.y - (r.pass a.port).y) σ = (b.port.y - (r.pass a.port).y) τ

lemma Embeds.via (h : Embeds a b r) (k : Embeds b c s) :
    Embeds a c (r.via s) := by
  refine ⟨k.inj.comp h.inj, (fun i j e => k.strict _ _ (h.strict i j e)), ?_⟩
  intro σ τ eq
  have dis : c.port.y - ((r.via s).pass a.port).y =
      (c.port.y - (s.pass b.port).y) + Dial.wire s.slot (b.port.y - (r.pass a.port).y) := by
    rw [← Route.pass_pass]
    simp only [Route.pass, Rod.y_send, Dial.wire_sub]
    abel
  simp only [dis, LinearMap.add_apply, Dial.wire_apply]
  rw [h.late _ (τ ∘ s.slot), k.late _ τ]
  · exact fun j hj => eq j fun i => hj (r.slot i)
  · exact fun j hj => eq (s.slot j) fun i => k.strict _ _ (hj i)

end Bundle

/-- The `Replica` condition strengthened: the descendant's state actually
contains n copies of the original data (records and sensors) after pullback,
slot embeddings and translations; embeddings across different copies need not
be disjoint (synchronization). -/
def Descendant (special : File V → Prop) (rigid : Bool) (a b : Bundle V)
    (o : Pole) (e : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ Generated special b.file ∧ b.Ready rigid o (n * e) ∧
  ∃ r : Fin n → Route a.file.A.C a.file.L b.file.A.C b.file.L,
    Function.Surjective (fun x i => (r i).peek x) ∧
    (∀ i, a.Embeds b (r i)) ∧
    b.port.code = (⨆ i, a.port.code.pull (r i).peek) ∧
    (∑ᶠ i, (r i).route a.file.q) ≤ b.file.q ∧
    ∀ i X e', X ≤ a.port.code → a.file.Sends a.port.y X o e' →
      b.file.Sends b.port.y (X.pull (r i).peek) o e'

namespace Descendant

variable {a b c : Bundle V} {rigid : Bool} {o : Pole} {e : ℝ} {m n : ℕ}

theorem replica (h : Descendant special rigid a b o e n) : Replica special rigid a b o e n := by
  obtain ⟨pos, gen, ready, r, full, emb, code, room, sends⟩ := h
  refine ⟨pos, gen, ready, _, full, fun i => ?_, code, sends⟩
  have inc : (r i).route a.file.q ≤ b.file.q :=
    (part_fin (fun i => (r i).route a.file.q) i).trans room
  refine Bundle.shadow_send _ _ _ _ _ (emb i).strict ((r i).inc inc) ?_ (emb i).late
  rw [code]
  exact le_iSup (fun i => a.port.code.pull (r i).peek) i

lemma trans
    (h : Descendant special rigid a b o e m)
    (k : Descendant special rigid b c o (m * e) n) :
    Descendant special rigid a c o e (n * m) := by
  obtain ⟨pos, _, _, r, full, emb, code, room, sends⟩ := h
  obtain ⟨pos', gen, ready, s, full', emb', code', room', sends'⟩ := k
  let E : Fin n × Fin m ≃ Fin (n * m) := finProdFinEquiv
  let via (i : Fin n × Fin m) := (r i.2).via (s i.1)
  refine ⟨Nat.mul_pos pos' pos, gen, ?_, (fun i => via (E.symm i)), ?_,
    (fun i => (emb (E.symm i).2).via (emb' (E.symm i).1)), ?_, ?_, ?_⟩
  · rwa [Nat.cast_mul, mul_assoc]
  · intro y
    choose z hz using fun i => full (fun j => y (E (i, j)))
    obtain ⟨x, rfl⟩ := full' z
    refine ⟨x, funext fun i => ?_⟩
    exact (congrFun (hz (E.symm i).1) (E.symm i).2).trans (congrArg y (E.apply_symm_apply i))
  · rw [code', code]
    simp_rw [code_pull_iSup]
    rw [E.symm.iSup_comp (g := fun i => a.port.code.pull (via i).peek), iSup_prod]
    rfl
  · rw [finsum_comp_equiv E.symm (f := fun i => (via i).route a.file.q), finsum_prod]
    refine le_trans (fin_mono fun i => ?_) room'
    unfold via
    simp_rw [← Route.route_route, ← Route.finsum]
    exact (s i).mono room
  · intro i X e' hX hs
    refine sends' (E.symm i).1 _ _ ?_ (sends (E.symm i).2 X e' hX hs)
    rw [code]
    exact (Code.pull_mono hX _).trans (le_iSup (fun i => a.port.code.pull (r i).peek) (E.symm i).2)

lemma one (ha : Generated special a.file) (h : a.Ready rigid o e) :
    Descendant special rigid a a o e 1 := by
  refine ⟨Nat.zero_lt_one, ha, by simpa using h, (fun _ => ⟨id, id, 0⟩), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun y => ⟨y 0, funext fun i => congrArg y (Subsingleton.elim _ _)⟩
  · refine fun _ => ⟨Function.injective_id, fun _ _ lt => lt, fun _ _ _ => ?_⟩
    simp [Route.pass]
  · rw [iSup_const]
    rfl
  · change (∑ᶠ _ : Fin 1, a.file.q.send id id 0) ≤ _
    simp [finsum_eq_sum_of_fintype]
  · exact fun _ _ _ _ h => h

end Descendant

/-! ## The graft lemma -/

namespace Law

variable {l : Law special}

/-- Splice data for the graft lemma. `base` is the first recipe and
`cut` is the output used as an input to another recipe `later`, which
accepts some number of copies thereof.
-/
structure Splice (l : Law special) where
  base : l.Ticket
  cut : base.step.file.Point
  mem : cut.rod ∈ base.pool
  later : l.Socket cut.bundle
  pos : 0 < later.count

abbrev Splice.outer (x : Splice l) := x.later.ticket x.base.result

/-- Remaining outputs to be replicated when grafting, with orientation
and price. -/
structure Petals (x : Splice l) where
  J : Type
  [finite : Finite J]
  p : J → x.base.step.file.Point
  o : J → Pole
  e : J → ℝ
  room : {x.cut.rod} + File.rods p ≤ x.base.pool
  ready j : (p j).bundle.Ready l.rigid (o j) (e j)

attribute [instance] Petals.finite

/-- The graft lemma, K:combined together with alignment. -/
def Graft (l : Law special) : Prop :=
  ∀ (x : Splice l) (y : Petals x), ∃ (t : l.Ticket) (p : y.J → t.step.file.Point),
    (∀ h, t.budget h = x.later.count * (x.base.budget h - h x.cut.bundle) + x.outer.budget h) ∧
    File.rods p ≤ t.pool ∧
    ∀ j, Descendant special l.rigid (y.p j).bundle (p j).bundle (y.o j) (y.e j) x.later.count

end Law

/-!
## Replication and splitting
-/

section

namespace Law

variable {l : Law special}

lemma Graft.balance
    (graft : l.Graft) (sl : StripLaw V special)
    {h} (hh : l.MinimalHeight h)
    (t : l.Ticket) (cut : t.step.file.Point)
    {J : Type} [Finite J] (p : J → t.step.file.Point)
    (room : {cut.rod} + File.rods p ≤ t.pool)
    (o : J → Pole) (e : J → ℝ)
    (r : ∀ j, (p j).bundle.Ready l.rigid (o j) (e j))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (u : l.Ticket) (q : J → u.step.file.Point),
      0 < n ∧ File.rods q ≤ u.pool ∧
      (∀ j, Descendant special l.rigid (p j).bundle (q j).bundle (o j) (e j) n) ∧
      u.budget h ≤ n * (t.budget h - h cut.bundle + δ) := by
  obtain ⟨s, pos, hb⟩ := l.extract sl hh cut.bundle t.result δ hδ
  have mem : cut.rod ∈ t.pool :=
    Multiset.singleton_le.mp (le_self_add.trans room)
  obtain ⟨u, q, eqn, pool, rep⟩ :=
    graft ⟨t, cut, mem, s, pos⟩ ⟨J, p, o, e, room, r⟩
  refine ⟨_, u, q, pos, pool, rep, ?_⟩
  rw [eqn, mul_add]
  exact add_le_add le_rfl hb.le

lemma Graft.single (graft : l.Graft) (sl : StripLaw V special)
    {h} (hh : l.MinimalHeight h)
    (t : l.Ticket) (p : t.step.file.Point) (hp : p.rod ∈ t.pool) :
    h p.bundle ≤ t.budget h := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have room : {p.rod} + File.rods (fun i : Empty => p) ≤ t.pool := by
    rw [File.rods, finsum_of_isEmpty, add_zero, Multiset.singleton_le]
    exact hp
  obtain ⟨n, u, _, pos, _, _, bound⟩ :=
    graft.balance sl hh t p _ room Empty.elim Empty.elim (fun i => i.elim) ε hε
  have hmul := (hh.1.budget_nonneg u).trans bound
  have := nonneg_of_mul_nonneg_right hmul (by exact_mod_cast pos)
  linarith only [this]

lemma Graft.split (graft : l.Graft) (sl : StripLaw V special)
    {h} (hh : l.MinimalHeight h) (t : l.Ticket)
    {J : Type} [Finite J] (p : J → t.step.file.Point)
    (hp : File.rods p ≤ t.pool) (o : J → Pole) (e : J → ℝ)
    (r : ∀ j, (p j).bundle.Ready l.rigid (o j) (e j)) (keep : Option J)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : J → ℕ) (b : J → Bundle V),
      (∀ j, Descendant special l.rigid (p j).bundle (b j) (o j) (e j) (n j)) ∧
      (∀ j, keep = some j → b j = (p j).bundle ∧ n j = 1) ∧
      (∑ᶠ j, h (b j) / n j) ≤ t.budget h + ε := by
  induction hk : Nat.card J using Nat.strong_induction_on generalizing t J ε with
  | h k ih =>
    cases isEmpty_or_nonempty J

    · refine ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, ?_⟩
      rw [finsum_of_isEmpty]
      exact add_nonneg (hh.1.budget_nonneg _) hε.le

    obtain ⟨j, key⟩ : ∃ j, ∀ i, keep = some i → i = j := by
      cases keep with
      | none => exact ⟨Classical.arbitrary _, nofun⟩
      | some j => exact ⟨j, fun i e => (Option.some.inj e).symm⟩
    let K := {i // i ≠ j}
    have lt : Nat.card K < k := by
      let := Fintype.ofFinite J
      rw [←hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_lt (x := j) (by simp)

    rw [File.rods, finsum_split _ j] at hp
    obtain ⟨m, u, q, pos, pool, rep, bound⟩ :=
      graft.balance sl hh t (p j) (fun i : K => p i) hp _ _ (fun i => r i)
        (ε / 2) (half_pos hε)
    have hm : 0 < (m : ℝ) := by exact_mod_cast pos
    obtain ⟨n, b, rep', _, bill⟩ :=
      ih _ lt u q pool _ _ (fun i => (rep i).2.2.1) none
        (m * (ε / 2)) (mul_pos hm (half_pos hε)) rfl

    refine ⟨fun i => if hi : i = j then 1 else n ⟨i, hi⟩ * m,
      fun i => if hi : i = j then (p j).bundle else b ⟨i, hi⟩, ?_, ?_, ?_⟩
    all_goals dsimp only
    · intro i
      split
      · subst i
        exact Descendant.one t.result (r j)
      · rename_i hi
        exact (rep ⟨i, hi⟩).trans (rep' _)
    · intro i hi
      rw [key i hi, dite_eq_left rfl, dite_eq_left rfl]
      exact ⟨rfl, rfl⟩
    · rw [finsum_split _ j, dite_eq_left rfl, dite_eq_left rfl, Nat.cast_one, div_one]
      have sz : (∑ᶠ i, h (b i) / n i) ≤ m * ((t.budget h + ε) - h (p j).bundle) := by
        linarith only [bill, bound]
      rw [← div_le_iff₀' hm] at sz
      rw [← le_sub_iff_add_le']
      apply le_of_eq_of_le _ sz
      let := Fintype.ofFinite K
      simp only [finsum_eq_sum_of_fintype, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dite_eq_right i.property, dite_eq_right i.property, Nat.cast_mul, ← div_div]

end Law

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

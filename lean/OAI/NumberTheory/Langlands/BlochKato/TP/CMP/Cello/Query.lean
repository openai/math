module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Node.Pin
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Score
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello.Vec

/-!
# Cell queries

Downsets corresponding to II `TR:cell-def`. We use closed
inequalities on lag hulls rather than actual supports. For overlap
require a *single* trigger working on a whole hull, simplifying
local gluing.

Face parameters needn't carry any validity conditions: the X
condition requires the packed set to be present. Everything here
is also defined regardless of whether the face is in the base.

Instead of the marked vertex we allow arbitrary upper caps per
vertex; these will serve a small variation of the deletion argument.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

variable {D : Deck} {A B : Pack D} {I J : Finset ℕ} {i : ℕ} {t : Times}

def Deck.quota (D : Deck) : ℝ := D.n / 1000

/-- Geometry settings for one state. -/
structure Dial (D : Deck) where
  cap : ℕ → ℝ
  budget : ℝ
  low : ℝ
  trig : ℝ
  rich : D.quota ≤ budget
  low_lb : -D.ρ ≤ low
  low_ub : low ≤ 0
  trig_lb : -D.ρ ≤ trig
  trig_ub : trig ≤ D.ρ / 4

def Pack.leaves (A : Pack D) (J : Finset ℕ) := J.erase A.r

namespace Pack

lemma mem_leaves : i ∈ A.leaves J ↔ i ≠ A.r ∧ i ∈ J := Finset.mem_erase

lemma leaves_sub (A : Pack D) (J : Finset ℕ) : A.leaves J ⊆ J := J.erase_subset _

lemma leaves_mono (A : Pack D) (h : I ⊆ J) : A.leaves I ⊆ A.leaves J :=
  Finset.erase_subset_erase _ h

end Pack

instance : Inhabited (Node D) := ⟨Node.freeEnd D⟩

abbrev Query (A : Pack D) (J : Finset ℕ) := Vec (A.leaves J) (Node D)

def Node.fee (p : Node D) : ℝ := D.σ * p.s

lemma Node.fee_nonneg (p : Node D) : 0 ≤ p.fee :=
  mul_nonneg D.σ_pos.le (Nat.cast_nonneg _)

lemma Node.fee_mono : Monotone (@Node.fee D) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s_mono h)) D.σ_pos.le

lemma Node.fee_free {p : Node D} (hp : p.s = 0) : p.fee = 0 := by simp [fee, hp]

namespace Query

variable {p q : Query A J}

def fee (q : Query A J) : ℝ := ∑ i ∈ A.leaves J, (q i).fee

lemma fee_nonneg (q : Query A J) : 0 ≤ q.fee :=
  Finset.sum_nonneg (fun _ _ => Node.fee_nonneg _)

lemma fee_le (q : Query A J) (hi : i ∈ A.leaves J) : (q i).fee ≤ q.fee :=
  Finset.single_le_sum (f:=fun i => (q i).fee) (fun _ _ => Node.fee_nonneg _) hi

lemma fee_mono (h : p ≤ q) : p.fee ≤ q.fee :=
  Finset.sum_le_sum (fun i _ => Node.fee_mono (Vec.val_le h i))

def charge (q : Query A J) : ℕ := ∑ i ∈ A.leaves J, (q i).charge

lemma charge_mono (h : p ≤ q) : p.charge ≤ q.charge :=
  Finset.sum_le_sum (fun i _ => Node.charge_mono (Vec.val_le h i))

lemma charge_strict (h : p ≤ q) (hi : i ∈ A.leaves J) (hlt : p i < q i)
    (hne : (q i).s ≠ 0) : p.charge < q.charge :=
  Finset.sum_lt_sum (fun j _ => Node.charge_mono (Vec.val_le h j))
    ⟨i, hi, Node.charge_strict hlt hne⟩

def project (q : Query A J) (I : Finset ℕ) : Query A I := q.see (A.leaves I)

lemma project_apply (q : Query A J) (hi : i ∈ A.leaves I) : q.project I i = q i :=
  Vec.see_apply q hi

lemma project_self (q : Query A J) : q.project J = q := q.see_self

lemma fee_project (q : Query A J) (h : I ⊆ J) : (q.project I).fee ≤ q.fee := by
  calc
    _ = ∑ i ∈ A.leaves I, (q i).fee := Finset.sum_congr rfl (fun i hi => by rw [project_apply q hi])
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (A.leaves_mono h)
      (fun _ _ _ => Node.fee_nonneg _)

lemma charge_project (q : Query A J) (h : I ⊆ J) : (q.project I).charge ≤ q.charge := by
  calc
    _ = ∑ i ∈ A.leaves I, (q i).charge := Finset.sum_congr rfl (fun i hi => by rw [project_apply q hi])
    _ ≤ _ := Finset.sum_le_sum_of_subset (A.leaves_mono h)

/-- Lag hulls. -/
def Hit (q : Query A J) (t : Times) : Prop :=
  ∀ i ∈ A.leaves J, A.lag t i ∈ (q i).hull

lemma Hit.project (hq : q.Hit t) (h : I ⊆ J) : (q.project I).Hit t := by
  intro i hi
  rw [project_apply q hi]
  exact hq i (A.leaves_mono h hi)

lemma Hit.mono (hp : p.Hit t) (h : p ≤ q) : q.Hit t :=
  fun i hi => Node.hull_mono (Vec.val_le h i) (hp i hi)

end Query

namespace Dial

variable {p q : Query A J} {d : Dial D}

def Allows (d : Dial D) (A : Pack D) (i : ℕ) (x : ℝ) : Prop :=
  A.Band d.low i x ∧ x ≤ d.cap i

/-- The cell downset. -/
structure X (d : Dial D) (q : Query A J) : Prop where
  pack : A.U ⊆ J
  root : A.offset ≤ d.cap A.r
  leaves : ∀ i ∈ A.leaves J, ∀ x ∈ (q i).hull, d.Allows A i x
  fee : q.fee ≤ d.budget

/-- Trigger test. Only looks at the packed coordinates of the query. -/
def Trigger (d : Dial D) (B : Pack D) (q : Query A J) : Prop :=
  B < A ∧ ∀ t : Times,
    (∀ i ∈ A.leaves A.U, A.lag t i ∈ (q i).hull) →
    B.Score A.U t d.trig

/-- Overlap slice for B. -/
def Slice (d : Dial D) (B : Pack D) (q : Query A J) : Prop :=
  d.X q ∧ d.Trigger B q

/-- The overlap downset. -/
def Y (d : Dial D) (q : Query A J) : Prop :=
  ∃ B, d.Slice B q

lemma Y.x (h : d.Y q) : d.X q := h.choose_spec.1

lemma X.lower (h : d.X q) (hp : p ≤ q) : d.X p :=
  ⟨h.pack, h.root, fun i hi x hx =>
    h.leaves i hi x (Node.hull_mono (Vec.val_le hp i) hx),
    (Query.fee_mono hp).trans h.fee⟩

lemma Trigger.lower (h : d.Trigger B q) (hp : p ≤ q) : d.Trigger B p :=
  ⟨h.1, fun t ht => h.2 t (fun i hi => Node.hull_mono (Vec.val_le hp i) (ht i hi))⟩

lemma Slice.lower (h : d.Slice B q) (hp : p ≤ q) : d.Slice B p :=
  ⟨h.1.lower hp, h.2.lower hp⟩

lemma Y.lower (h : d.Y q) (hp : p ≤ q) : d.Y p :=
  ⟨_, h.choose_spec.lower hp⟩

lemma X.project (h : d.X q) (ha : A.U ⊆ I) (hi : I ⊆ J) : d.X (q.project I) := by
  refine ⟨ha,h.root,fun j hj => ?_, (q.fee_project hi).trans h.fee⟩
  rw [q.project_apply hj]
  exact h.leaves j (A.leaves_mono hi hj)

lemma Trigger.congr (h : d.Trigger B q) {p : Query A I}
    (e : ∀ i ∈ A.leaves A.U, p i = q i) : d.Trigger B p :=
  ⟨h.1, fun t ht => h.2 t (fun i hi => by rw [← e i hi]; exact ht i hi)⟩

lemma Slice.project (h : d.Slice B q) (ha : A.U ⊆ I) (hi : I ⊆ J) :
    d.Slice B (q.project I) :=
  ⟨h.1.project ha hi, h.2.congr (fun _ hj => q.project_apply (A.leaves_mono ha hj))⟩

lemma Y.project (h : d.Y q) (ha : A.U ⊆ I) (hi : I ⊆ J) :
    d.Y (q.project I) :=
  ⟨_, h.choose_spec.project ha hi⟩

lemma low_le (d : Dial D) : d.low ≤ D.ρ := d.low_ub.trans D.ρ_pos.le

lemma Allows.pos {x : ℝ} (h : d.Allows A i x) : 0 < x := h.1.pos d.low_lb

lemma X.center (h : d.X q) (hi : i ∈ A.leaves J) : d.Allows A i (q i).center :=
  h.leaves i hi _ (Node.center_mem _)

lemma X.cap_pos (h : d.X q) (hi : i ∈ J) : 0 < d.cap i := by
  by_cases e : i = A.r
  · rw [e]
    exact (D.δ_pos.trans_le A.offset_lb).trans_le h.root
  · have hc := h.center (Pack.mem_leaves.mpr ⟨e,hi⟩)
    exact hc.pos.trans_le hc.2

lemma X.packed (h : d.X q) (hi : i ∈ A.leaves A.U) : (q i).s ≠ 0 := by
  intro he
  have hx := (h.center (A.leaves_mono h.pack hi)).1.small d.low_lb (A.leaves_sub _ hi)
  linarith [(Node.center_free he).1]

lemma X.allows (h : d.X q) (ht : q.Hit t) (hi : i ∈ J) : d.Allows A i (A.lag t i) := by
  by_cases e : i = A.r
  · rw [e, Pack.lag_root]
    exact ⟨Pack.band_root d.low_le, h.root⟩
  · have hl := Pack.mem_leaves.mpr ⟨e,hi⟩
    exact h.leaves i hl _ (ht i hl)

lemma X.possible (h : d.X q) (ht : q.Hit t) : A.Possible J t :=
  ⟨h.pack, fun hi => (h.allows ht hi).1.weaken d.low_lb⟩

lemma Slice.score (h : d.Slice B q) (ht : q.Hit t) : B.Score J t d.trig :=
  ((h.1.possible ht).earlier h.2.1 d.trig_lb).mp
    (h.2.2 t (fun _ hi => ht _ (A.leaves_mono h.1.pack hi)))

def level (d : Dial D) := ⌊d.budget / D.σ⌋₊

lemma le_level {k : ℕ} (hk : D.σ * k ≤ d.budget) : k ≤ d.level :=
  Nat.le_floor ((le_div_iff₀' D.σ_pos).mpr hk)

lemma budget_pos (d : Dial D) : 0 < d.budget :=
  (div_pos D.n_pos (by norm_num)).trans_le d.rich

lemma level_fee (d : Dial D) : D.σ * d.level ≤ d.budget :=
  (le_div_iff₀' D.σ_pos).mp (Nat.floor_le (div_nonneg d.budget_pos.le D.σ_pos.le))

lemma level_fee_gt (d : Dial D) : d.budget < D.σ * (d.level+1) :=
  (div_lt_iff₀' D.σ_pos).mp (Nat.lt_floor_add_one _)

lemma level_pos (d : Dial D) : 0 < d.level := by
  have h := d.rich
  unfold Deck.quota at h
  change 1 ≤ d.level
  apply le_level
  rw [Nat.cast_one]
  linarith [D.many', D.scales]

lemma X.layer (h : d.X q) (hi : i ∈ A.leaves J) : (q i).s ≤ d.level :=
  le_level ((q.fee_le hi).trans h.fee)

lemma X.rack (h : d.X q) (hi : i ∈ A.leaves J) :
    q i ∈ Node.rack D d.level (d.cap i) := by
  rw [Node.mem_rack, abs_of_pos (h.center hi).pos]
  exact ⟨h.layer hi,(h.center hi).2⟩

lemma finite_x (d : Dial D) (A : Pack D) (J : Finset ℕ) :
    {q : Query A J | d.X q}.Finite :=
  (Vec.box _ (fun i => Node.rack D d.level (d.cap i))).finite_toSet.subset
    (fun _ h => Vec.mem_box.mpr (fun _ hi => X.rack h hi))

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Cello

module
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith

/-!
# Deterministic walk debt rule

One debt process per slot; token number increases with each additional
ε of maximum debt attained. This file treats one slot.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Hunt

def seg (n a b : ℕ) : Finset (Fin n) := {f | a ≤ f.val ∧ f.val < b}

lemma mem_seg {n a b : ℕ} {f : Fin n} : f ∈ seg n a b ↔ a ≤ f.val ∧ f.val < b := by
  simp [seg]

lemma seg_all (n) : seg n 0 n = Finset.univ := by
  ext
  simp [mem_seg]

lemma seg_self (n k) : seg n k k = ∅ := by
  ext
  simp [mem_seg]

variable {n : ℕ}

lemma seg_card {a b} (h : b ≤ n) : (seg n a b).card = b - a := by
  rw [← Nat.card_Ico]
  refine Finset.card_bij (fun f _ ↦ f.val) (fun f hf ↦ Finset.mem_Ico.mpr (mem_seg.mp hf))
    (fun _ _ _ _ e ↦ Fin.ext e) ?_
  intro k hk
  have := Finset.mem_Ico.mp hk
  exact ⟨⟨k, this.2.trans_le h⟩, mem_seg.mpr this, rfl⟩

variable (ε : ℝ) (c : ℕ) (D : Fin n → ℝ)

/-- Cumulative debt. -/
def debt (k : ℕ) : ℝ := ∑ f ∈ seg n 0 k, D f

lemma debt_zero : debt D 0 = 0 := by simp [debt, seg_self]

lemma debt_succ {k} (hk : k < n) :
    debt D (k+1) = D ⟨k,hk⟩ + debt D k := by
  have eq : seg n 0 (k+1) = insert ⟨k,hk⟩ (seg n 0 k) := by
    ext
    rw [mem_seg, Finset.mem_insert, mem_seg, Fin.ext_iff]
    dsimp
    omega
  rw [debt, eq, Finset.sum_insert (by simp [mem_seg]), debt]

lemma debt_inc {k t : ℕ} (h : k ≤ t) : debt D t = debt D k + ∑ f ∈ seg n k t, D f := by
  have eq : seg n 0 t = seg n 0 k ∪ seg n k t := by
    ext
    rw [mem_seg, Finset.mem_union, mem_seg, mem_seg]
    omega
  rw [debt, eq, Finset.sum_union, debt]
  exact Finset.disjoint_left.mpr fun _ a b ↦ (mem_seg.mp a).2.not_ge (mem_seg.mp b).1

def reached (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (c+1)).filter fun j ↦ ∃ t ≤ k, j * ε ≤ debt D t

lemma mem_reached {k j} :
    j ∈ reached ε c D k ↔ j ≤ c ∧ ∃ t ≤ k, j * ε ≤ debt D t := by
  simp [reached]

lemma reached_nonempty (k) : (reached ε c D k).Nonempty :=
  ⟨0, (mem_reached ..).mpr ⟨Nat.zero_le _,0,Nat.zero_le _,by simp [debt_zero]⟩⟩

/-- Token number after k queries. -/
def token (k : ℕ) : ℕ := (reached ε c D k).max' (reached_nonempty ..)

lemma token_le (k) : token ε c D k ≤ c :=
  ((mem_reached ..).mp ((reached ε c D k).max'_mem _)).1

lemma le_token {ε : ℝ} (h : 0 ≤ ε) (c) (D : Fin n → ℝ) {k j} :
    j ≤ token ε c D k ↔ j ≤ c ∧ ∃ t ≤ k, j * ε ≤ debt D t := by
  constructor
  · intro le
    obtain ⟨hc,t,ht,u⟩ := (mem_reached ..).mp ((reached ε c D k).max'_mem
      (reached_nonempty ..))
    exact ⟨le.trans hc,t,ht,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr le) h).trans u⟩
  · intro hp
    exact (reached ε c D k).le_max' _ ((mem_reached ..).mpr hp)

lemma debt_congr {D D' : Fin n → ℝ} {k} (h : ∀ f, f.val < k → D f = D' f) :
    debt D k = debt D' k :=
  Finset.sum_congr rfl fun f hf ↦ h f (mem_seg.mp hf).2

lemma token_congr {D D' : Fin n → ℝ} {k} (h : ∀ f, f.val < k → D f = D' f) :
    token ε c D k = token ε c D' k := by
  unfold token
  congr 1
  ext j
  rw [mem_reached, mem_reached]
  refine and_congr_right' (exists_congr fun t ↦ and_congr_right fun ht ↦ ?_)
  rw [debt_congr (D' := D') fun f hf ↦ h f (hf.trans_le ht)]

/-- Good null walk (conditioned on having candidates in this slot). -/
def GoodNull : Prop := 0 < c → (c * ε ≤ debt D n ∧ ∀ f, D f ≤ ε^2)

/-- First crossing of candidate level. -/
def Start (j k : ℕ) : Prop :=
  j * ε ≤ debt D k ∧ ∀ t < k, debt D t < j * ε

/-- Good target walk on suffix. -/
def Pass (k : ℕ) : Prop :=
  ∀ t, k < t → t ≤ n → ∑ f ∈ seg n k t, D f ≤ ε - 2*ε^2

variable {ε c D}

lemma GoodNull.token_end (h : GoodNull ε c D) (he : 0 ≤ ε) : token ε c D n = c := by
  refine le_antisymm (token_le ..) ?_
  rcases c.eq_zero_or_pos with rfl | hpos
  · exact Nat.zero_le _
  exact (le_token he c D).mpr ⟨le_rfl,n,le_rfl,(h hpos).1⟩

lemma Start.unique {j k k'} (h : Start ε D j k) (h' : Start ε D j k') : k = k' := by
  rcases lt_trichotomy k k' with l | rfl | l
  · exact ((h'.2 k l).not_ge h.1).elim
  · rfl
  · exact ((h.2 k' l).not_ge h'.1).elim

lemma GoodNull.overshoot (h : GoodNull ε c D) (he : 0 ≤ ε)
    {j k} (hj : j < c) (hk : k ≤ n) (s : Start ε D j k) :
    debt D k ≤ j * ε + ε^2 := by
  cases k with
  | zero =>
    rw [debt_zero]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) he) (sq_nonneg _)
  | succ k =>
    rw [debt_succ D hk, add_comm]
    exact add_le_add (s.2 k (Nat.lt_succ_self k)).le ((h (by omega)).2 _)

lemma GoodNull.exists_start (h : GoodNull ε c D) (he : 0 < ε) (he' : ε < 1)
    {j} (hj : j < c) : ∃ k : Fin n, Start ε D j k.val := by
  have gap : j * ε + ε^2 < debt D n := by
    calc
      _ < ((j:ℝ) + 1) * ε := by nlinarith
      _ ≤ c * ε := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) he.le
      _ ≤ _ := (h (by omega)).1
  have endpt : j * ε ≤ debt D n := by nlinarith
  have ex : ∃ k, j * ε ≤ debt D k := ⟨n,endpt⟩
  have le : Nat.find ex ≤ n := Nat.find_min' ex endpt
  have s : Start ε D j (Nat.find ex) := ⟨Nat.find_spec ex,
    fun _ l ↦ lt_of_not_ge (Nat.find_min ex l)⟩
  refine ⟨⟨Nat.find ex,lt_of_le_of_ne le ?_⟩,s⟩
  intro eq
  have u := h.overshoot he.le hj le s
  rw [eq] at u
  exact gap.not_ge u

def splice (D E : Fin n → ℝ) (k : Fin n) (f : Fin n) : ℝ :=
  if k ≤ f then E f else D f

/-- Winner-token consistency for the mixed walk. -/
lemma token_splice (he : 0 < ε) (he' : ε < 1) (h : GoodNull ε c D)
    {j} (hj : j < c) {k : Fin n} (s : Start ε D j k.val)
    {E : Fin n → ℝ} (hp : Pass ε E k.val) {t} (ht : t ≤ n) :
    token ε c (splice D E k) t = j ↔ k.val ≤ t := by
  let X := splice D E k
  have pre u (hu : u ≤ k.val) : debt X u = debt D u :=
    debt_congr fun f hf ↦ ite_eq_right (not_le_of_gt (hf.trans_le hu))
  have bound u (hu : u ≤ n) : debt X u < ((j:ℝ) + 1) * ε := by
    have ov := h.overshoot he.le hj k.isLt.le s
    rcases lt_trichotomy u k.val with l | rfl | l
    · rw [pre u l.le]
      linarith [s.2 u l]
    · rw [pre _ le_rfl]
      nlinarith
    · have eq : ∑ f ∈ seg n k.val u, X f = ∑ f ∈ seg n k.val u, E f :=
        Finset.sum_congr rfl fun _ hf ↦ ite_eq_left (mem_seg.mp hf).1
      rw [debt_inc X l.le, pre _ le_rfl, eq]
      nlinarith [hp u l hu]
  have le : token ε c X t ≤ j := by
    by_contra! lt
    obtain ⟨-,u,hu,v⟩ := (le_token he.le c X).mp (show j+1 ≤ _ from lt)
    push_cast at v
    exact (bound u (hu.trans ht)).not_ge v
  change token ε c X t = _ ↔ _
  rw [le_antisymm_iff, and_iff_right le, le_token he.le]
  constructor
  · rintro ⟨-,u,hu,v⟩
    by_contra! lt
    rw [pre u (hu.trans lt.le)] at v
    exact (s.2 u (hu.trans_lt lt)).not_ge v
  · exact fun kt ↦ ⟨hj.le,k.val,kt,(pre _ le_rfl).symm ▸ s.1⟩

section

open MeasureTheory

variable {Ω : Type*} {m : MeasurableSpace Ω}

lemma mAnd {p q : Ω → Prop}
    (hp : MeasurableSet[m] {ω | p ω}) (hq : MeasurableSet[m] {ω | q ω}) :
    MeasurableSet[m] {ω | p ω ∧ q ω} := hp.inter hq

lemma mAll {ι : Sort*} [Countable ι] {p : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet[m] {ω | p ω i}) :
    MeasurableSet[m] {ω | ∀ i, p ω i} := by
  rw [Set.ofPred_forall]
  exact .iInter h

lemma mEx {ι : Sort*} [Countable ι] {p : Ω → ι → Prop}
    (h : ∀ i, MeasurableSet[m] {ω | p ω i}) :
    MeasurableSet[m] {ω | ∃ i, p ω i} := by
  rw [Set.ofPred_exists]
  exact .iUnion h

variable {X : Ω → Fin n → ℝ} (hX : ∀ f, Measurable[m] (fun ω ↦ X ω f))
include hX

lemma debt_meas (k) : Measurable[m] (fun ω ↦ debt (X ω) k) :=
  Finset.measurable_sum _ fun f _ ↦ hX f

lemma token_meas (he : 0 ≤ ε) (c k j) :
    MeasurableSet[m] {ω | token ε c (X ω) k = j} := by
  have le i : MeasurableSet[m] {ω | i ≤ token ε c (X ω) k} := by
    simp only [le_token he]
    exact mAnd (.const _) (mEx fun t ↦ mAnd (.const _) (measurableSet_le measurable_const
      (debt_meas hX t)))
  have eq (i : ℕ) : i = j ↔ j ≤ i ∧ ¬ j + 1 ≤ i := by omega
  simp only [eq]
  exact mAnd (le j) (le (j+1)).compl

lemma goodNull_meas (ε c) : MeasurableSet[m] {ω | GoodNull ε c (X ω)} :=
  mAll fun _ ↦ mAnd (measurableSet_le measurable_const (debt_meas hX n))
    (mAll fun f ↦ measurableSet_le (hX f) measurable_const)

lemma start_meas (ε j k) : MeasurableSet[m] {ω | Start ε (X ω) j k} :=
  mAnd (measurableSet_le measurable_const (debt_meas hX k))
    (mAll fun t ↦ mAll fun _ ↦ measurableSet_lt (debt_meas hX t) measurable_const)

lemma pass_meas (ε k) : MeasurableSet[m] {ω | Pass ε (X ω) k} :=
  mAll fun _ ↦ mAll fun _ ↦ mAll fun _ ↦ measurableSet_le
    (Finset.measurable_sum _ fun f _ ↦ hX f) measurable_const

end

end OAI.NumberTheory.BSD.C04.G.Hunt

module

public import OAI.NumberTheory.BSD.C08.Split.Gadget.Graph

import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite probability lemmas for the splitting construction

1. Supermodular lower probabilities in finite dimension (for use with lengths of
   intersections with a fixed subobject).
2. For a sparse graph sampler, propagate a small error that is measured under a
   probability distribution, with an existential choice outside the probability.
   This will be used for a finite set of conjugators. The colouring argument takes
   one replica per possible choice.
3. Entropy estimate: exponentially bounded density doesn't defeat a sufficiently small
   marginal in product sampling, in the sense that the new marginals are small on average.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C08.Split.GadgetProof
open Finset
open scoped BigOperators

variable {X I : Type} [Fintype X] [Fintype I]

structure Weights (X : Type) [Fintype X] where
  w : X → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

namespace Weights
variable (p : Weights X)

def avg (f : X → ℝ) : ℝ := ∑ x, p.w x * f x

lemma avg_const (a : ℝ) : p.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, p.total, one_mul]

lemma avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : p.avg f ≤ p.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

lemma avg_le {f : X → ℝ} {b : ℝ} (h : ∀ x, f x ≤ b) : p.avg f ≤ b :=
  (p.avg_mono h).trans_eq (p.avg_const b)

lemma avg_add (f g : X → ℝ) : p.avg (fun x => f x + g x) = p.avg f + p.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_sum (f : X → I → ℝ) :
    p.avg (fun x => ∑ i, f x i) = ∑ i, p.avg (fun x => f x i) := by
  simp only [avg, mul_sum]
  exact sum_comm

lemma avg_expect (f : X → I → ℝ) :
    p.avg (fun x => 𝔼 i, f x i) = 𝔼 i, p.avg (fun x => f x i) := by
  simp only [avg, mul_expect, expect_sum_comm]

def prob (P : X → Prop) : ℝ := p.avg fun x => ind (P x)

lemma prob_nonneg (P : X → Prop) : 0 ≤ p.prob P :=
  sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (ind_nonneg _)

lemma prob_le_one (P : X → Prop) : p.prob P ≤ 1 :=
  p.avg_le fun _ => ind_le_one _

lemma prob_not (P : X → Prop) : p.prob (fun x => ¬ P x) = 1 - p.prob P := by
  rw [eq_sub_iff_add_eq, prob, prob, ← avg_add]
  apply Eq.trans _ (p.avg_const 1)
  congr
  ext x
  by_cases h : P x <;> simp [h]

lemma prob_mem (s : Finset X) : p.prob (fun x => x ∈ s) = ∑ x ∈ s, p.w x := by
  classical
  simp [prob, avg, ind]

lemma prob_eq (x : X) : p.prob (· = x) = p.w x := by simpa using p.prob_mem {x}

/-- Dominate a normalized supermodular lower probability. -/
lemma dominate (f : Set X → ℝ) (hempty : f ∅ = 0) (huniv : f Set.univ = 1)
    (hmono : Monotone f)
    (hsuper : ∀ s t, f s + f t ≤ f (s ∩ t) + f (s ∪ t)) :
    ∃ p : Weights X, ∀ P : X → Prop, f {x | P x} ≤ p.prob P := by
  classical
  have aux (s : Finset X) :
      ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ ∑ x ∈ s, w x = f ↑s ∧
        ∀ t ⊆ s, f ↑t ≤ ∑ x ∈ t, w x := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp [hempty]⟩
    | @insert x s hx ih =>
      obtain ⟨w, hw, he, ht⟩ := ih
      let d := f (insert x (s : Set X)) - f ↑s
      let v := Function.update w x d
      have vx : v x = d := Function.update_self ..
      have agree (y) (h : y ≠ x) : v y = w y := Function.update_of_ne h ..
      have sums (t) (h : t ⊆ s) : ∑ y ∈ t, v y = ∑ y ∈ t, w y :=
        sum_congr rfl fun y hy => agree y (by rintro rfl; exact hx (h hy))
      refine ⟨v, fun y => ?_, ?_, fun t h => ?_⟩
      · rcases eq_or_ne y x with rfl|hy
        · rw [vx]; exact sub_nonneg.mpr (hmono (Set.subset_insert _ _))
        · rw [agree y hy]; exact hw y
      · rw [sum_insert hx, sums _ (Subset.refl _), he, vx, sub_add_cancel, coe_insert]
      · by_cases hx' : x ∈ t
        · let r := t.erase x
          have rs : r ⊆ s := fun y hy =>
            (mem_insert.mp (h (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
          rw [← insert_erase hx', sum_insert (notMem_erase _ _), vx, sums r rs, coe_insert]
          apply le_trans _ (add_le_add le_rfl (ht r rs))
          have br : (r : Set X) ⊆ s := rs
          have q := hsuper (insert x (r : Set X)) s
          rw [Set.insert_inter_of_notMem (t := (s : Set X)) hx, Set.inter_eq_left.mpr br,
            Set.insert_union, Set.union_eq_self_of_subset_left br] at q
          cash only [q]
        · have ts : t ⊆ s := fun y hy =>
            (mem_insert.mp (h hy)).resolve_left (by rintro rfl; exact hx' hy)
          rw [sums t ts]
          exact ht t ts
  obtain ⟨w, hw, he, ht⟩ := aux univ
  let q : Weights X := ⟨w, hw, by simpa [huniv] using he⟩
  refine ⟨q, fun P => ?_⟩
  let t := {x | P x}.toFinset
  have ts : (t : Set X) = {x | P x} := Set.coe_toFinset _
  have hP : (fun x => x ∈ t) = P := by ext; simp [t]
  rw [← ts, ← hP, q.prob_mem]
  exact ht t (subset_univ _)

/-- Independent replicas. -/
def iid (J : Type) [DecidableEq J] [Fintype J] : Weights (J → X) where
  w x := ∏ j, p.w (x j)
  nonneg _ := prod_nonneg fun _ _ => p.nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp [p.total]

lemma iid_prob [DecidableEq I] (P : I → X → Prop) :
    (p.iid I).prob (fun x => ∀ i, P i (x i)) = ∏ i, p.prob (P i) := by
  unfold prob avg
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  congr 1
  beta_reduce
  by_cases h : ∀ i, P i (x i)
  · rw [ind_pos h]; simp [h]
  · rw [ind_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (prod_eq_zero (mem_univ i) (ind_neg hi)).symm

end Weights

section propagate
variable {n m D : ℕ} [NeZero n] {Y : Type}

/-- From a finite family of (bad) pair relations, make the replica relation. -/
def replica (R : I → Y → Y → Prop) (a b : I → Y) : Prop :=
  ∀ i, R i (a i) (b i)

/-- Propagate a small error from graph edges to random pairs. The error is measured under
a fixed law, using a different choice on each edge. The argument uses expansion for a
larger replica alphabet. Importantly, choices are deterministic (outside the probability). -/
theorem Samples.propagate [Nonempty I]
    {G : Fin D → Matching n m} {R : I → Y → Y → Prop} {μ : ℝ}
    (h : Samples G (replica R) μ)
    (p : Weights X) (y : Fin n → X → Y)
    (g : Fin D → Fin m → I) (κ : ℝ)
    (hg : ∀ d, 𝔼 k, p.prob (fun x =>
      R (g d k) (y ((G d).e k).i x) (y ((G d).e k).j x)) ≤ κ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ c : Fin n → Fin n → I,
      𝔼 i, 𝔼 j, p.prob (fun x => R (c i j) (y i x) (y j x)) ≤
        τ + (μ + D * κ) / τ ^ Fintype.card I := by
  classical
  let e (i j : Fin n) l := p.prob (fun x => R l (y i x) (y j x))
  let P (i j : Fin n) := ∏ l, e i j l
  have nn (i j l) : 0 ≤ e i j l := p.prob_nonneg _
  have le (i j l) : e i j l ≤ 1 := p.prob_le_one _
  have bound (i j l) : P i j ≤ e i j l := by
    rw [← prod_singleton (e i j) l]
    exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _)
      (fun _ _ => nn ..) (fun _ _ _ => le ..)
  have havg : 𝔼 i, 𝔼 j, P i j ≤ μ + D * κ := by
    let q := p.iid I
    let col (s : I → X) (i : Fin n) (l : I) := y i (s l)
    have prod_eq (i j) :
        q.avg (fun s => ind (replica R (col s i) (col s j))) = P i j :=
      p.iid_prob (fun l x => R l (y i x) (y j x))
    have H := q.avg_mono (fun s => h (col s))
    simp only [Weights.avg_add, Weights.avg_sum, Weights.avg_expect, prod_eq,
      Weights.avg_const] at H
    refine H.trans (add_le_add le_rfl ?_)
    rw [show D * κ = ∑ _ : Fin D, κ by simp]
    refine sum_le_sum fun d _ => ?_
    exact (expect_le_expect (fun k _ => bound _ _ (g d k))).trans (hg d)
  choose c hc hmin using fun i j => exists_min_image univ (e i j) univ_nonempty
  let t := τ ^ Fintype.card I
  have ht : 0 < t := pow_pos hτ _
  have hpoint (i j) : e i j (c i j) ≤ τ + P i j / t := by
    rcases le_total (e i j (c i j)) τ with hsmall | hbig
    · exact hsmall.trans (le_add_of_nonneg_right
        (div_nonneg (prod_nonneg fun _ _ => nn ..) ht.le))
    · refine (le ..).trans ((one_le_div ht |>.mpr ?_).trans (le_add_of_nonneg_left hτ.le))
      rw [show t = ∏ _l : I, τ by simp [t]]
      exact prod_le_prod₀ (fun _ _ => hτ.le) fun l _ => hbig.trans (hmin i j l (mem_univ _))
  refine ⟨c, (expect_le_expect (fun i _ =>
    expect_le_expect (fun j _ => hpoint i j))).trans ?_⟩
  simp only [expect_add_distrib, Fintype.expect_const, ← expect_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right havg ht.le)

end propagate

/-- A small-entropy-cost concentration bound. No lower bound on the sample size needed.
We use Option Unit to record a rare event (some) and failure to hit it (none). -/
theorem entropy (B ε : ℝ) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ (m : ℕ) (_ : NeZero m) (p : Weights (Fin m → Option Unit)),
      (∀ x, p.w x ≤ B^m * ∏ i, if x i = some () then α else 1) →
      𝔼 i, p.prob (fun x => x i = some ()) ≤ ε := by
  obtain ⟨t, ht⟩ := exists_nat_gt (2/ε)
  let a := min ε 1 / (4*B)
  have ha : 0 < a := by cash
  have ha' : a ≤ 1 := by cash
  refine ⟨a^t, pow_pos ha _, fun m _ p h => ?_⟩
  let f (x : Fin m → Option Unit) := 𝔼 i, ind (x i = some ())
  have hm : 0 < m := NeZero.pos _
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hB0 : 0 ≤ B := by cash
  have pt (x) : p.w x * f x ≤ p.w x * (ε/2) + (B*a)^m := by
    let k := #{i | x i = some ()}
    rcases le_total (t*k) m with lo | hi
    · have : f x = (k:ℝ) / m := by
        unfold f
        rw [Fintype.expect_eq_sum_div_card]
        have step (i) : ind (x i = some ()) = if x i = some () then 1 else 0 := by
          split
          · exact ind_pos (by assumption)
          · exact ind_neg (by assumption)
        simp [step, k]
      have lo' : (t:ℝ) * k ≤ m := by exact_mod_cast lo
      have fx : f x ≤ ε/2 := by cash only [this, ht, hε, lo', hm']
      exact (mul_le_mul_of_nonneg_left fx (p.nonneg x)).trans
        (le_add_of_nonneg_right (by positivity))
    · have fx : f x ≤ 1 := expect_le univ_nonempty fun _ _ => ind_le_one _
      refine (mul_le_of_le_one_right (p.nonneg x) fx).trans ((h x).trans ?_)
      rw [← prod_filter, prod_const, ← pow_mul]
      refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (p.nonneg x) (by positivity)))
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ha.le ha' hi) (pow_nonneg hB0 m)
  calc
    _ = p.avg f := (p.avg_expect _).symm
    _ ≤ ∑ x, (p.w x * (ε/2) + (B*a)^m) := sum_le_sum fun x _ => pt x
    _ = ε/2 + (2*(B*a))^m := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_const,
        nsmul_eq_mul, card_univ, Fintype.card_fun]
      simp [mul_pow]
    _ ≤ ε := by
      rw [show 2 * (B*a) = min ε 1 / 2 by cash]
      have : (min ε 1 / 2)^m ≤ (min ε 1 / 2)^1 :=
        pow_le_pow_of_le_one (by cash) (by cash) hm
      rw [pow_one] at this
      cash only [this]

end OAI.NumberTheory.BSD.C08.Split.GadgetProof

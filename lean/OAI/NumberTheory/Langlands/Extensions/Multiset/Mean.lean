module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.Sums
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Mean polygon
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset
open Extensions

open scoped BigOperators

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Componentwise average of the increasingly sorted multisets. Intended when
each multiset has cardinality `n`. -/
noncomputable def orderMean (n : ℕ) (s : Finset ι) (f : ι → Multiset R) : Multiset R :=
  tabulate n fun i ↦ 𝔼 a ∈ s, (f a).orderStat i

variable {n : ℕ} {s : Finset ι} {f : ι → Multiset R}

@[simp] lemma card_orderMean : (orderMean n s f).card = n := card_tabulate

variable (h : ∀ a ∈ s, (f a).card = n)
include h

lemma orderStat_orderMean (i) :
    (orderMean n s f).orderStat i = 𝔼 a ∈ s, (f a).orderStat i := by
  rcases lt_or_ge i n with hi|hi
  · apply orderStat_tabulate _ hi
    exact fun _ _ he hj ↦ Finset.expect_le_expect fun a ha ↦ orderStat_mono he (by rwa [h a ha])
  · rw [orderStat_of_ge (by simpa)]
    exact (Finset.expect_eq_zero fun a ha ↦ orderStat_of_ge (by rwa [h a ha])).symm

lemma lowSum_orderMean (k) : (orderMean n s f).lowSum k = 𝔼 a ∈ s, (f a).lowSum k := by
  induction k with
  | zero => simp
  | succ k ih => simp_rw [lowSum_succ, ih, orderStat_orderMean h, Finset.expect_add_distrib]

lemma sum_orderMean : (orderMean n s f).sum = 𝔼 a ∈ s, (f a).sum := by
  rw [← lowSum_of_ge (show (orderMean n s f).card ≤ n by simp), lowSum_orderMean h]
  exact Finset.expect_congr rfl fun a ha ↦ lowSum_of_ge (h a ha).le

lemma highSum_orderMean (k) : (orderMean n s f).highSum k = 𝔼 a ∈ s, (f a).highSum k := by
  rw [highSum_eq_sub, sum_orderMean h, card_orderMean, lowSum_orderMean h,
    ← Finset.expect_sub_distrib]
  refine Finset.expect_congr rfl fun a ha ↦ ?_
  rw [highSum_eq_sub, h a ha]

/-- Tied entries of the mean force ties at the corresponding positions
in every sample. -/
lemma orderStat_eq_of_orderMean_eq {i j} (hij : i ≤ j) (hj : j < n)
    (he : (orderMean n s f).orderStat i = (orderMean n s f).orderStat j)
    {a} (ha : a ∈ s) :
    (f a).orderStat i = (f a).orderStat j := by
  have hle (b) (hb : b ∈ s) : (f b).orderStat i ≤ (f b).orderStat j :=
    orderStat_mono hij (by rwa [h b hb])
  by_contra hn
  rw [orderStat_orderMean h, orderStat_orderMean h] at he
  exact he.not_lt (Finset.expect_lt_expect hle ⟨a, ha, (hle a ha).lt_of_ne hn⟩)

end OAI.NumberTheory.Langlands.Extensions.Multiset

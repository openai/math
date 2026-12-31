module

public import OAI.NumberTheory.Langlands.Place.Weight
import OAI.NumberTheory.Langlands.Place.ProductFormula
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.FinPlace.Absolute
import OAI.NumberTheory.Langlands.FinPlace.AlmostUnram
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Translates for JS

A product-formula lemma used to amplify through sparse diagonal samples.
For finitely many distinct centers `b k` in a number field, a large translate
`a + m` (`m` a natural number) accumulates log proximity at finite places of
at least `(#centers/2) log m`, using at most one center per place (which can
vary with the place). We retain only hits with valuation gain at least that
of the residue prime; dropping the rest costs O(1) *in total*, by unramified
discreteness away from finitely many places.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

open Langlands

open _root_.NumberField Finset Filter Real

variable {K : Type} [Field K] [NumberField K]

private lemma logs {x : K} (hx : x ≠ 0) :
    (∑ᶠ v : FinPlace K, v.toPlace.weight * (-log (v.toPlace.abv x))) =
      ∑ v : InfinitePlace K, v.toPlace.weight * log (v x) := by
  have h : (∑ᶠ v : Place K, v.weight * log (v.abv x)) = 0 := by
    rw [← zero_mul ((Module.finrank ℚ K : ℝ)⁻¹), ← log_one,
      ← Place.product_formula_real hx, log_finprod, finsum_mul]
    · apply finsum_congr
      intro v
      rw [coe_modulus, Place.norm_algebraMap, log_pow, Place.weight]
      ring
    intro v
    rw [coe_modulus, Place.norm_algebraMap]
    exact pow_pos (v.abv.pos hx) _
  simp_rw [mul_neg]
  rw [finsum_neg_distrib, neg_eq_iff_add_eq_zero, add_comm]
  refine Eq.trans ?_ h
  refine (Place.finsum_split (fun v : Place K ↦ v.weight * log (v.abv x)) ?_).symm
  change ∀ᶠ v : Place K in cofinite, v.weight * log (v.abv x) = 0
  filter_upwards [Place.eventually_abv_eq_one hx] with v hv
  rw [hv, log_one, mul_zero]

open WithZeroMulInt in
private lemma deep_unram {v : FinPlace K} (hu : v.absRamIdx = 1)
    {x : K} (hne : x ≠ 0) (hx : v.toPlace.abv x < 1) :
    log (v.p.val) ≤ -log (v.toPlace.abv x) := by
  rw [le_neg, ← log_inv, ← v.abv_p]
  apply log_le_log (v.toPlace.abv.pos hne)
  rw [v.abv_eq] at hx
  have lt := (toNNReal_lt_one_iff v.one_lt_scale).mp hx
  rw [v.abv_eq, v.abv_eq]
  apply (toNNReal_strictMono v.one_lt_scale).monotone
  have e : v.valuation K x ≠ 0 := (map_ne_zero _).mpr hne
  rw [← WithZero.exp_log e, ← WithZero.exp_zero, WithZero.exp_lt_exp] at lt
  rw [← WithZero.exp_log e, ← map_natCast (algebraMap (𝓞 K) K),
    v.valuation_of_algebraMap, v.intValuation_p, hu, WithZero.exp_le_exp]
  omega

variable {ι : Type} [Fintype ι] [Nonempty ι]

/-- Finite-support local error budget for separation and ramification. -/
private def cost (b : ι → K) (v : FinPlace K) : ℝ :=
  (∑ i, ∑ k, |log (v.toPlace.abv (b k - b i))|) +
  if v.absRamIdx = 1 then 0 else log v.p.val

omit [Nonempty ι] in
private lemma eventually_cost (b : ι → K) :
    ∀ᶠ v : FinPlace K in cofinite, cost b v = 0 := by
  have h : ∀ᶠ v : FinPlace K in cofinite,
      ∀ (i k : ι), log (v.toPlace.abv (b k - b i)) = 0 := by
    simp only [eventually_all]
    intro i k
    by_cases e : b k - b i = 0
    · simp [e]
    filter_upwards [Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one e)] with v hv
    rw [hv, log_one]
  filter_upwards [h, FinPlace.almost_every_ramIdx (algebraMap ℚ K)] with v hv he
  have hu : v.absRamIdx = 1 := v.ramIdx_rat.symm.trans he
  simp [cost, hv, hu]

private lemma local_pick {b : ι → K} (hb : Function.Injective b)
    (x : K) (hx : ∀ i, x - b i ≠ 0) (v : FinPlace K) :
    ∃ r : ℝ,
      -log (v.toPlace.abv (∏ i, (x - b i))) ≤ cost b v + r ∧
      (r ≠ 0 → log v.p.val ≤ r ∧ ∃ i, v.toPlace.abv (x - b i) ≤ exp (-r)) := by
  classical
  obtain ⟨k, -, hk⟩ := exists_min_image univ (fun i => v.toPlace.abv (x - b i)) univ_nonempty
  have hi (i : ι) : 0 < v.toPlace.abv (x - b i) := v.toPlace.abv.pos (hx i)
  rw [map_prod, log_prod (fun i _ => (hi i).ne'), ← sum_neg_distrib,
    ← add_sum_erase _ _ (mem_univ k)]
  -- Pay for all *other* centers from the first error budget.
  have hs : ∑ i ∈ univ.erase k, -log (v.toPlace.abv (x - b i)) ≤
      ∑ i, ∑ j, |log (v.toPlace.abv (b j - b i))| := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset k _)
      (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _)))
    refine sum_le_sum ?_
    · intro i him
      refine le_trans ?_ (single_le_sum (f := fun j => |log (v.toPlace.abv (b j - b i))|)
        (fun _ _ => abs_nonneg _) (mem_univ k))
      refine le_trans (neg_le_neg <| log_le_log
        (v.toPlace.abv.pos (sub_ne_zero.mpr (hb.ne (ne_of_mem_erase him).symm))) ?_) (neg_le_abs _)
      rw [show b k - b i = -(x - b k) + (x - b i) by ring]
      exact (v.isNonarchimedean _ _).trans (max_le
        ((v.toPlace.abv.map_neg _).trans_le (hk i (mem_univ _))) le_rfl)
  -- Closest hit: either deep or covered by ramification budget.
  have paid : 0 ≤ (if v.absRamIdx = 1 then 0 else log v.p.val) :=
    ite_nonneg le_rfl (log_nonneg (by exact_mod_cast v.p.property.one_lt.le))
  by_cases h : log v.p.val ≤ -log (v.toPlace.abv (x - b k))
  · refine ⟨_, ?_, fun _ => ⟨h, k, by rw [neg_neg, exp_log (hi k)]⟩⟩
    rw [add_comm]
    exact add_le_add_left (hs.trans (le_add_of_nonneg_right paid)) _
  refine ⟨0, ?_, fun he => (he rfl).elim⟩
  rw [add_zero, cost, add_comm]
  refine add_le_add hs ?_
  split
  · rename_i hu
    rw [neg_nonpos]
    exact log_nonneg (le_of_not_gt (fun lt => h (deep_unram hu (hx _) lt)))
  · exact le_of_not_ge h

omit [Nonempty ι] in
private lemma arch_large (a : K) (b : ι → K) :
    ∀ᶠ m : ℕ in atTop, (∀ i, a + (m : K) - b i ≠ 0) ∧
      (Fintype.card ι : ℝ) * (log m - log 2) ≤
        ∑ v : InfinitePlace K, v.toPlace.weight * log (v (∏ i, (a + m - b i))) := by
  have he : ∀ᶠ m : ℕ in atTop, ∀ (v : InfinitePlace K) i,
      (m : ℝ) / 2 ≤ v (a + m - b i) := by
    simp only [eventually_all]
    intro v i
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (2 * v (b i - a)))] with m hm
    have h := v.toPlace.abv.add_le (a + m - b i) (b i - a)
    simp only [Place.abv_infinite] at h
    rw [show a + m - b i + (b i - a) = m by ring, v.map_natCast] at h
    linarith
  filter_upwards [eventually_gt_atTop 0, he] with m hm he'
  have half : 0 < (m : ℝ) / 2 := by positivity
  have hp (v : InfinitePlace K) (i) := half.trans_le (he' v i)
  constructor
  · intro i
    obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
    exact fun e => (hp v i).ne' (by rw [e, map_zero])
  conv_lhs =>
    rw [← one_mul (_ * _), ← Place.sum_weight_infinite K, sum_mul]
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ v.toPlace.weight_pos.le
  rw [map_prod, log_prod (fun i _ => (hp v i).ne'), ← log_div
    (by positivity : (m : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  simpa using sum_le_sum (s := univ) (fun i _ => log_le_log half (he' v i))

private lemma to_finite {f g r : FinPlace K → ℝ}
    (hf : ∀ᶠ v in cofinite, f v = 0) (hg : ∀ᶠ v in cofinite, g v = 0)
    (hr : ∀ v, f v ≤ g v + v.toPlace.weight * r v) :
    ∃ s : Finset (FinPlace K), (∀ v ∈ s, r v ≠ 0) ∧
      (∑ᶠ v, f v) - (∑ᶠ v, g v) ≤ ∑ v ∈ s, v.toPlace.weight * r v := by
  let t := (eventually_cofinite.mp (hf.and hg)).toFinset
  have ht (v) (hv : v ∉ t) : f v = 0 ∧ g v = 0 := by simpa [t] using hv
  refine ⟨t.filter (fun v => r v ≠ 0), fun v hv => (mem_filter.mp hv).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ (s := t)
      (fun v hv => of_not_not fun h => hv (ht v h).1),
    finsum_eq_sum_of_support_subset _ (s := t)
      (fun v hv => of_not_not fun h => hv (ht v h).2),
    ← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun v _ => (sub_le_iff_le_add'.mpr (hr v)).trans ?_
  by_cases h : r v = 0 <;> simp [h]

/-- Large translates accumulate disjoint deep hits among diagonal samples.
The proximity `r` uses natural logarithm (so depth `r/log p` at prime `p`). -/
public lemma diagonal_hits (a : K) {b : ι → K} (hb : Function.Injective b) :
    ∀ᶠ m : ℕ in atTop, ∃ (s : Finset (FinPlace K)) (r : FinPlace K → ℝ),
      (∀ v ∈ s, log v.p.val ≤ r v ∧ ∃ i, v.toPlace.abv (a + m - b i) ≤ exp (-r v)) ∧
      (Fintype.card ι : ℝ) / 2 * log m ≤ ∑ v ∈ s, v.toPlace.weight * r v := by
  let g (v : FinPlace K) := v.toPlace.weight * cost b v
  have hg : ∀ᶠ v in cofinite, g v = 0 := by
    filter_upwards [eventually_cost b] with v hv
    simp [g, hv]
  have pos : 0 < (Fintype.card ι : ℝ) / 2 := by positivity
  filter_upwards [arch_large a b,
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop pos).eventually
      (eventually_ge_atTop (Fintype.card ι * log 2 + finsum g))] with m hm hm'
  choose r hr hdeep using local_pick hb (a + m) hm.1
  let x := ∏ i, (a + m - b i)
  have hx : x ≠ 0 := prod_ne_zero_iff.mpr fun i _ => hm.1 i
  let f (v : FinPlace K) := v.toPlace.weight * (-log (v.toPlace.abv x))
  have hf : ∀ᶠ v in cofinite, f v = 0 := by
    filter_upwards [Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one hx)] with v hv
    simp [f, hv]
  have paid (v) : f v ≤ g v + v.toPlace.weight * r v := by
    dsimp [f, g]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hr v) v.toPlace.weight_pos.le
  obtain ⟨s, hs, hs'⟩ := to_finite hf hg paid
  refine ⟨s, r, fun v hv => hdeep v (hs v hv), le_trans ?_ hs'⟩
  apply sub_le_sub (hm.2.trans_eq (logs hx).symm) le_rfl |>.trans' ?_
  dsimp only [Function.comp_apply] at hm'
  linarith only [hm']

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.JS

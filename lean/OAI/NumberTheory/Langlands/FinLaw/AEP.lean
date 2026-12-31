module

public import OAI.NumberTheory.Langlands.FinLaw.EntropyPi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Asymptotic equipartition

Exponential tails in i.i.d. products, by the exponential moment bound.
In particular atom sizes are typically within two specified exponential
rates straddling Shannon entropy.
-/

public section

namespace OAI.NumberTheory.Langlands.FinLaw

open Filter Topology
open Real (exp log)
universe u v

variable {α : Type u} (p : FinLaw α)

lemma exists_expect_exp_lt {f : α → ℝ} (h : p.expect f < 0) :
    ∃ t > 0, p.expect (fun x => exp (t * f x)) < 1 := by
  let g (t : ℝ) := p.expect (fun x => exp (t * f x))
  have hd : HasDerivAt g (p.expect f) 0 := by
    unfold g expect
    refine HasDerivAt.fun_sum fun x _ => HasDerivAt.const_mul _ ?_
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (f x)).exp
  obtain ⟨t, ht', ht⟩ := ((hd.tendsto_slope_zero_right.eventually (gt_mem_nhds h)).and
    self_mem_nhdsWithin).exists
  change 0 < t at ht
  change _ • (g (0 + t) - g 0) < 0 at ht'
  have hz : g 0 = 1 := by simp [g]
  rw [smul_eq_mul, zero_add, hz, inv_mul_lt_iff₀ ht, mul_zero,
    sub_neg] at ht'
  exact ⟨t,ht,ht'⟩

/-- One-sided exponential concentration of i.i.d. sums. -/
lemma exists_exp_bound_pi_sum_ge {f : α → ℝ} {r : ℝ} (hr : p.expect f < r) :
    ∃ c > 0, ∀ (ι : Type v) [Fintype ι],
      (pi (fun _ : ι => p)).prob {x | Fintype.card ι * r ≤ ∑ i, f (x i)} ≤
        exp (-(Fintype.card ι * c)) := by
  obtain ⟨t,ht,h⟩ := p.exists_expect_exp_lt (f := fun x => f x - r) (by
    rwa [expect_sub, expect_const, sub_neg])
  let g (x) := exp (t * (f x - r))
  have hg : 0 < p.expect g := by
    obtain ⟨x,hx⟩ := p.support_nonempty
    exact (p.expect_pos_iff (fun _ _ => (Real.exp_pos _).le)).mpr ⟨x,hx,Real.exp_pos _⟩
  refine ⟨-log (p.expect g), neg_pos.mpr (Real.log_neg hg h), fun ι _ => ?_⟩
  rw [prob_def, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hg]
  have he := expect_prod_pi (fun _ : ι => p) (fun _ => g)
  rw [Finset.prod_const, Finset.card_univ] at he
  rw [← he]
  apply expect_mono
  intro x _
  simp only [g, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hx : Fintype.card ι * r ≤ ∑ i, f (x i)
  · simpa [hx] using Real.one_le_exp (mul_nonneg ht.le (sub_nonneg.mpr hx))
  · simp [hx, Real.exp_nonneg]

lemma exists_exp_bound_pi_sum_le {f : α → ℝ} {r : ℝ} (hr : r < p.expect f) :
    ∃ c > 0, ∀ (ι : Type v) [Fintype ι],
      (pi (fun _ : ι => p)).prob {x | ∑ i, f (x i) ≤ Fintype.card ι * r} ≤
        exp (-(Fintype.card ι * c)) := by
  have h : p.expect (fun x => -f x) < -r := by rwa [expect_neg, neg_lt_neg_iff]
  simpa only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff] using p.exists_exp_bound_pi_sum_ge h

lemma aep_small_mass {r : ℝ} (hr : p.shannon < r) :
    ∃ c > 0, ∀ (ι : Type v) [Fintype ι],
      (pi (fun _ : ι => p)).prob
        {x | pi (fun _ : ι => p) x ≤ exp (-(Fintype.card ι * r))} ≤
      exp (-(Fintype.card ι * c)) := by
  obtain ⟨c,hc,h⟩ := p.exists_exp_bound_pi_sum_ge (f := p.info) hr
  refine ⟨c,hc,fun ι _ => le_trans ?_ (h ι)⟩
  apply prob_mono_of_mem
  intro x hx he
  rw [Set.mem_ofPred_eq, ← info_pi _ hx, info, ← neg_le_neg_iff, neg_neg,
    Real.log_le_iff_le_exp ((pi _).pos hx)]
  exact he

lemma aep_large_mass {r : ℝ} (hr : r < p.shannon) :
    ∃ c > 0, ∀ (ι : Type v) [Fintype ι],
      (pi (fun _ : ι => p)).prob
        {x | exp (-(Fintype.card ι * r)) ≤ pi (fun _ : ι => p) x} ≤
      exp (-(Fintype.card ι * c)) := by
  obtain ⟨c,hc,h⟩ := p.exists_exp_bound_pi_sum_le (f := p.info) hr
  refine ⟨c,hc,fun ι _ => le_trans ?_ (h ι)⟩
  apply prob_mono_of_mem
  intro x hx he
  rw [Set.mem_ofPred_eq, ← info_pi _ hx, info, ← neg_le_neg_iff, neg_neg,
    Real.le_log_iff_exp_le ((pi _).pos hx)]
  exact he

lemma exists_small_set (r : ℝ) :
    ∃ s : Finset α, (s.card : ℝ) ≤ exp r ∧
      p.prob (↑s : Set α)ᶜ ≤ p.prob {x | p x ≤ exp (-r)} := by
  let s := p.support.filter fun x => exp (-r) ≤ p x
  refine ⟨s,?_,?_⟩
  · have h : ∑ _ ∈ s, exp (-r) ≤ ∑ x ∈ s, p x := Finset.sum_le_sum fun x hx =>
      (Finset.mem_filter.mp hx).2
    rw [← p.prob_finset, Finset.sum_const, nsmul_eq_mul, Real.exp_neg] at h
    have h' := h.trans (p.prob_le_one _)
    rwa [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul] at h'
  · apply p.prob_mono_of_mem
    intro x hx h
    exact le_of_not_ge (fun k => h (Finset.mem_filter.mpr ⟨hx,k⟩))

lemma aep_small_set {r : ℝ} (hr : p.shannon < r) :
    ∃ c > 0, ∀ (ι : Type v) [Fintype ι], ∃ s : Finset (ι → α),
      (s.card : ℝ) ≤ exp (Fintype.card ι * r) ∧
      (pi (fun _ : ι => p)).prob (↑s : Set (ι → α))ᶜ ≤ exp (-(Fintype.card ι * c)) := by
  obtain ⟨c,hc,h⟩ := p.aep_small_mass hr
  refine ⟨c,hc,fun ι _ => ?_⟩
  obtain ⟨s,hs,k⟩ := (pi (fun _ : ι => p)).exists_small_set (Fintype.card ι * r)
  exact ⟨s,hs,k.trans (h ι)⟩

lemma aep_small_set_map {β : Type*} (X : α → β) {r : ℝ} (hr : p.entropy X < r) :
    ∃ c > 0, ∀ (ι : Type v) [Fintype ι], ∃ s : Finset (ι → β),
      (s.card : ℝ) ≤ exp (Fintype.card ι * r) ∧
      (pi (fun _ : ι => p)).prob {x | (fun i => X (x i)) ∉ s} ≤
        exp (-(Fintype.card ι * c)) := by
  obtain ⟨c,hc,h⟩ := (p.map X).aep_small_set hr
  refine ⟨c,hc,fun ι _ => ?_⟩
  obtain ⟨s,hs,k⟩ := h ι
  rw [← map_pi, prob_map] at k
  exact ⟨s,hs,k⟩

end OAI.NumberTheory.Langlands.FinLaw

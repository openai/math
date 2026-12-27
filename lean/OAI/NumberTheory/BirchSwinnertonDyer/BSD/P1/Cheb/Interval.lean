module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Places
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Passing to intervals

An interval count is squeezed between two smooth counts for small windows:
the tests are exponentials restricted to intervals, and the overlap
from the signed formula produces the small smoothing.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Cheb

open Set Filter MeasureTheory
open scoped Topology

private def ind (U : Set ℝ) : ℝ → ℝ := U.indicator (fun _ ↦ 1)

section

variable {a b l r d δ : ℝ} {U : Set ℝ}

private def base (d a b y x : ℝ) :=
  (Ioo a b).indicator (fun z ↦ Real.exp (d * (z-y))) (x+y)

private lemma integrable_base (d a b y : ℝ) :
    Integrable (base d a b y) := by
  have hc : Continuous (fun z ↦ Real.exp (d * (z-y))) := by fun_prop
  have hi := (hc.integrableOn_Icc (μ := volume) (a := a) (b := b)).mono_set Ioo_subset_Icc_self
  exact (hi.integrable_indicator measurableSet_Ioo).comp_add_right _

private lemma constant_integral (h : l < r) (c : ℝ) :
    (∫ _x in Ioo l r, c) = c * (r-l) := by
  simp [Real.volume_real_Ioo_of_le h.le, mul_comm]

private lemma smooth_lower (hd : 0 ≤ d) (hδ : 0 < δ) (h : Ioo a b ⊆ U) (y : ℝ) :
    smooth d (-δ) 0 a (b-δ) y ≤ ind U y := by
  rw [smooth, div_le_iff₀ (by linarith), ← constant_integral (by linarith)]
  refine setIntegral_mono_on (integrable_base ..).integrableOn (integrable_const _)
    measurableSet_Ioo fun x hx ↦ ?_
  by_cases he : x+y ∈ Ioo a (b-δ)
  · have hy : y ∈ U := h ⟨by linarith [hx.2,he.1], by linarith [hx.1,he.2]⟩
    rw [ind, indicator_of_mem he, indicator_of_mem hy, Real.exp_le_one_iff, add_sub_cancel_right]
    exact mul_nonpos_of_nonneg_of_nonpos hd hx.2.le
  · rw [indicator_of_notMem he]
    exact indicator_nonneg (fun _ _ ↦ zero_le_one) _

private lemma smooth_upper (hd : 0 ≤ d) (hδ : 0 < δ) (h : U ⊆ Icc a b) (y : ℝ) :
    ind U y ≤ smooth d 0 δ a (b+δ) y := by
  rw [smooth, le_div_iff₀ (by linarith), ← constant_integral (by linarith)]
  refine setIntegral_mono_on (integrable_const _) (integrable_base ..).integrableOn
    measurableSet_Ioo fun x hx ↦ ?_
  by_cases hy : y ∈ U
  · have he : x+y ∈ Ioo a (b+δ) :=
      ⟨by linarith [hx.1,(h hy).1], by linarith [hx.2,(h hy).2]⟩
    rw [ind, indicator_of_mem he, indicator_of_mem hy, Real.one_le_exp_iff, add_sub_cancel_right]
    exact mul_nonneg hd hx.1.le
  · rw [ind, indicator_of_notMem hy]
    exact indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _

private lemma bounded_ind (h : U ⊆ Icc a b) :
    ∃ c, ∀ y, c < y → ind U y = 0 :=
  ⟨b, fun _ hy ↦ indicator_of_notMem (fun hy' ↦ hy.not_ge (h hy').2) _⟩

private lemma bounded_smooth :
    ∃ c, ∀ y, c < y → smooth d l r a b y = 0 := by
  refine ⟨b-l, fun y hy ↦ ?_⟩
  have : tent d l r a b y = 0 := by
    unfold tent
    refine Eq.trans ?_ (integral_zero ℝ ℝ (μ := volume.restrict (Ioo l r)))
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    exact indicator_of_notMem (fun he ↦ by linarith [hx.1,he.2]) _
  rw [smooth, this, zero_div]

end

variable {K : Type} [Field K] [NumberField K] [Places K] [IsGalois ℚ K]

private lemma summable_run {F : ℝ → ℝ} (hF : ∃ c, ∀ y, c < y → F y = 0)
    (S : Set (FPlace K)) (g : Gal(K/ℚ)) (d t : ℝ) :
    Summable (fun v ↦ toll S g d t v * F (Real.log v.p - t)) := by
  obtain ⟨c,h⟩ := hF
  apply summable_of_hasFiniteSupport
  apply (finite_place_log_le K (c+t)).subset
  intro v hv
  change Real.log v.p ≤ c+t
  by_contra! he
  exact hv (by simp only [h _ (by linarith : c < Real.log v.p - t), mul_zero])

private lemma run_mono {F G : ℝ → ℝ}
    (hF : ∃ c, ∀ y, c < y → F y = 0) (hG : ∃ c, ∀ y, c < y → G y = 0)
    {S : Set (FPlace K)} {g : Gal(K/ℚ)} {d t : ℝ} (h : F ≤ G) :
    run S g d F t ≤ run S g d G t :=
  (summable_run hF S g d t).tsum_le_tsum
    (fun _ ↦ mul_le_mul_of_nonneg_left (h _) (toll_nonneg ..)) (summable_run hG S g d t)

private lemma tendsto_interval {S : Set (FPlace K)} (hS : S ∈ cofinite)
    (g : Gal(K/ℚ)) {d : ℝ} (hd : 0 ≤ d) {a b : ℝ} (hab : a < b)
    {U : Set ℝ} (hL : Ioo a b ⊆ U) (hU : U ⊆ Icc a b) :
    Tendsto (run S g d (ind U)) atTop
      (𝓝 ((∫ x in a..b, Real.exp (d*x)) / Module.finrank ℚ K)) := by
  let I := fun c ↦ (∫ x in a..c, Real.exp (d*x)) / Module.finrank ℚ K
  have hc : Continuous I :=
    (intervalIntegral.continuous_primitive (Continuous.intervalIntegrable (by fun_prop)) _).div_const _
  change Tendsto _ _ (𝓝 (I b))
  rw [tendsto_order]
  constructor
  · intro z hz
    obtain ⟨c, hcb, hac, hzc⟩ : ∃ c, c < b ∧ a < c ∧ z < I c :=
      (show ∀ᶠ c in 𝓝[<] b, c < b ∧ a < c ∧ z < I c from
        eventually_mem_nhdsWithin.and (((eventually_gt_nhds hab).and
          ((hc.tendsto _).eventually (eventually_gt_nhds hz))).filter_mono
          nhdsWithin_le_nhds)).exists
    let δ := b-c
    have hδ : 0 < δ := sub_pos.mpr hcb
    have he : b-δ = c := sub_sub_cancel b c
    rw [← he] at hac hzc
    filter_upwards [(tendsto_smooth hS g d (neg_neg_of_pos hδ) hac.le).eventually
      (eventually_gt_nhds hzc)] with t ht
    exact ht.trans_le (run_mono bounded_smooth (bounded_ind hU) (smooth_lower hd hδ hL))
  · intro z hz
    obtain ⟨c, hbc, hcz⟩ : ∃ c, b < c ∧ I c < z :=
      (show ∀ᶠ c in 𝓝[>] b, b < c ∧ I c < z from
        eventually_mem_nhdsWithin.and (((hc.tendsto _).eventually
          (eventually_lt_nhds hz)).filter_mono nhdsWithin_le_nhds)).exists
    let δ := c-b
    have hδ : 0 < δ := sub_pos.mpr hbc
    have he : b+δ = c := add_sub_cancel b c
    rw [← he] at hcz hbc
    filter_upwards [(tendsto_smooth hS g d hδ (hab.trans hbc).le).eventually
      (eventually_lt_nhds hcz)] with t ht
    exact (run_mono (bounded_ind hU) bounded_smooth (smooth_upper hd hδ hU)).trans_lt ht

theorem frequently_frobOver_eq (g : Gal(K/ℚ)) :
    ∃ᶠ v : FPlace K in cofinite, v.frobOver ℚ = g := by
  intro h
  let S := {v : FPlace K | v.frobOver ℚ ≠ g}
  have lim := tendsto_interval (S := S) h g (le_refl 0) zero_lt_one
    Subset.rfl Ioo_subset_Icc_self
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, sub_zero, one_smul] at lim
  have hc : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  obtain ⟨t,ht⟩ := (lim.eventually (eventually_gt_nhds (one_div_pos.mpr hc))).exists
  exact ht.ne' (by simp [run, toll, S])

theorem frequently_localDegree_one (K : Type) [Field K] [NumberField K]
    [Places K] [IsGalois ℚ K] :
    ∃ᶠ v : FPlace K in cofinite, v.localDegree = 1 := by
  exact ((frequently_frobOver_eq (1 : Gal(K/ℚ))).and_eventually (unram_places K)).mono
    fun v hv ↦ split_unram v hv.2 hv.1

omit [IsGalois ℚ K] in
private lemma cofinite_places {S : Set Nat.Primes} (hS : S ∈ cofinite) :
    {v : FPlace K | v.p ∈ S} ∈ cofinite :=
  finite_places_above K (S := Sᶜ) hS

omit [IsGalois ℚ K] in
private lemma p_pos (v : FPlace K) : 0 < (v.p : ℝ) := by exact_mod_cast v.p.2.pos

theorem chebotarev_log {S : Set Nat.Primes} (hS : S ∈ cofinite)
    (g : Gal(K/ℚ)) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun t : ℝ => ∑' v : FPlace K,
      {v : FPlace K | v.p ∈ S ∧ v.frobOver ℚ = g ∧ Real.log v.p - t ∈ Ico a b}.indicator
        (fun v => (v.localDegree / (Module.finrank ℚ K : ℝ)) * Real.log v.p / v.p) v)
      atTop (𝓝 ((b - a) / Module.finrank ℚ K)) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have lim := tendsto_interval (cofinite_places hS) g (le_refl 0) h
    Ioo_subset_Ico_self Ico_subset_Icc_self
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one] at lim
  refine lim.congr fun t ↦ tsum_congr fun v ↦ ?_
  simp only [toll, ind, indicator, degWeight, _root_.Set.mem_ofPred_eq, zero_mul,
    add_zero, Real.exp_neg, Real.exp_log (p_pos v)]
  split_ifs <;> solve | simp [div_eq_mul_inv] | tauto

theorem chebotarev_mul {S : Set Nat.Primes} (hS : S ∈ cofinite)
    (g : Gal(K/ℚ)) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun x : ℝ => (∑' v : FPlace K,
      {v : FPlace K | v.p ∈ S ∧ v.frobOver ℚ = g ∧ (v.p : ℝ) ∈ Ioo (a*x) (b*x)}.indicator
        (fun v => (v.localDegree / (Module.finrank ℚ K : ℝ)) * Real.log v.p) v) / x)
      atTop (𝓝 ((b - a) / Module.finrank ℚ K)) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hb := ha.trans h
  have lim := tendsto_interval (cofinite_places hS) g zero_le_one (Real.log_lt_log ha h)
    Subset.rfl Ioo_subset_Icc_self
  simp only [one_mul, integral_exp, Real.exp_log ha, Real.exp_log hb] at lim
  apply (lim.comp Real.tendsto_log_atTop).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply, run, ← tsum_div_const]
  refine tsum_congr fun v ↦ ?_
  have he : Real.log v.p - Real.log x ∈ Ioo (Real.log a) (Real.log b) ↔
      (v.p : ℝ) ∈ Ioo (a*x) (b*x) := by
    rw [mem_Ioo, mem_Ioo, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
      ← Real.log_mul ha.ne' hx.ne', ← Real.log_mul hb.ne' hx.ne',
      Real.log_lt_log_iff (mul_pos ha hx) (p_pos v), Real.log_lt_log_iff (p_pos v) (mul_pos hb hx)]
  have hex : -Real.log v.p + (Real.log v.p - Real.log x) = -Real.log x := by ring
  simp only [toll, ind, indicator, degWeight, _root_.Set.mem_ofPred_eq, one_mul,
    he, hex, Real.exp_neg, Real.exp_log hx]
  split_ifs <;> solve | simp [div_eq_mul_inv] | tauto

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Cheb

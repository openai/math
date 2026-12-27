module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Fourier.FCharge
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Blend.Blend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Fourier.FSeries

/-!
# Fourier-weighted integral estimates by diameter counting

For BRS interpolation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

namespace Fourier

open Complex Set Filter MeasureTheory
open scoped Real Topology

variable {X x : ℝ}

/-! Bounding the divisor sum. -/

private lemma r_drop (hx : 0 ≤ x) : 4 * r x + r (x+1) / (x+1) ≤ 4 * r (x+1) := by
  have hp : 0 < x+1 := by positivity
  have hi : -1 ≤ -(x+1)⁻¹ := neg_le_neg (inv_le_one_of_one_le₀ (by linarith))
  have h := rpow_one_add_le_one_add_mul_self (p := 1/4) hi (by norm_num) (by norm_num)
  rw [show 1 + -(x+1)⁻¹ = x/(x+1) by field_simp; ring, Real.div_rpow hx hp.le] at h
  change r x / r (x+1) ≤ _ at h
  rw [div_le_iff₀ (r_pos hp)] at h
  rw [div_eq_mul_inv (r (x+1))]
  linarith only [h]

private lemma r_sum (N : ℕ) : ∑ k ∈ Finset.Icc 1 N, r k / k ≤ 4 * r N := by
  induction N with
  | zero => simp [r]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    exact (add_le_add ih le_rfl).trans (r_drop (Nat.cast_nonneg n))

private lemma triples_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 0 ≤ X →
    ∑ t ∈ triples X, (2:ℝ) / t.1 ≤ C * r X := by
  let e : ℝ := 1/8
  have he : 0 < e := by unfold e; norm_num
  obtain ⟨A, hA, h⟩ := BSD.Modular.Blend.tau_bound he
  let B := A * A * 3 ^ e * 2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B*4, by positivity, fun X hX => ?_⟩
  rw [mul_assoc]
  have rle := (r_sum ⌊X⌋₊).trans (mul_le_mul_of_nonneg_left
    (r_le (by positivity) (Nat.floor_le hX)) (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left rle hB.le)
  rw [Finset.mul_sum, triples, Finset.sum_sigma]
  refine Finset.sum_le_sum fun k hk => ?_
  simp only [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  calc
    _ ≤ (A * (k:ℝ)^e) * (A * ((k:ℝ)+2)^e) * (2 / k) := by
      gcongr
      · exact h k
      · simpa using h (k+2)
    _ ≤ (A * (k:ℝ)^e) * (A * (3*(k:ℝ))^e) * (2 / k) := by
      gcongr
      linarith
    _ = B * (r k / k) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), r,
        show 1/4 = e+e by unfold e; norm_num, Real.rpow_add (by linarith)]
      unfold B
      ring

/-! The Fourier weight. -/

private lemma even_integral {f : ℝ → ℝ} (hf : ∀ {a b}, IntegrableOn f (Ioc a b))
    (he : ∀ x, f (-x) = f x) :
    (∫ x in Ioc (-1) 1, f x) = 2 * ∫ x in Ioc 0 1, f x := by
  have hi {a b} : IntervalIntegrable f volume a b := ⟨hf, hf⟩
  have e : (∫ x in (0:ℝ)..1, f x) = ∫ x in (-1:ℝ)..0, f x := by
    simpa only [he, neg_zero] using intervalIntegral.integral_comp_neg (a := 0) (b := 1) f
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0) hi hi, ← e, two_mul]

def weight (X x : ℝ) := (|x| + X⁻¹)⁻¹

lemma weight_pos (hX : 0 < X) (x) : 0 < weight X x := by unfold weight; positivity

lemma continuous_weight (hX : 0 < X) : Continuous (weight X) :=
  (continuous_id.abs.add continuous_const).inv₀ fun x =>
    ne_of_gt (show 0 < |x| + X⁻¹ by positivity)

lemma weight_integral (hX : 1 ≤ X) :
    (∫ x in Ioc (-1) 1, weight X x) ≤ 2 * (1 + Real.log X) := by
  have hp := zero_lt_one.trans_le hX
  rw [even_integral (continuous_weight hp).integrableOn_Ioc (by simp [weight])]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  calc
    _ = ∫ x in Ioc 0 1, (x + X⁻¹)⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx => by rw [weight, abs_of_pos hx.1]
    _ = Real.log (1 + X⁻¹) + Real.log X := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_comp_add_right (·⁻¹) _,
        integral_inv_of_pos (by positivity) (by positivity),
        zero_add, div_inv_eq_mul, Real.log_mul (by positivity) hp.ne']
    _ ≤ _ := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + X⁻¹)
      linarith [inv_le_one_of_one_le₀ hX]

/-! Contribution of an individual diameter. -/

variable {t : Triple}

private lemma data (ht : t ∈ triples X) : 0 < t.1 ∧ 0 < spanD t ∧ 2 ≤ level t := by
  rw [triples, Finset.mem_sigma, Finset.mem_product] at ht
  have hm := Nat.pos_of_mem_divisors ht.2.1
  have hn := Nat.pos_of_mem_divisors ht.2.2
  exact ⟨(Finset.mem_Icc.mp ht.1).1, by unfold spanD; positivity, by unfold level; omega⟩

private def cost (X : ℝ) (t : Triple) :=
  ((abs : ℝ → ℝ) ⁻¹' diameter t).indicator (weight X)

private lemma cost_eq (ht : t ∈ triples X) (x) :
    cost X t x = weight X x * ticket 2 t |x| := by
  rw [cost, ticket, _root_.ite_eq_left (data ht).2.2]
  by_cases h : |x| ∈ diameter t
  · rw [indicator_of_mem (mem_preimage.mpr h), indicator_of_mem h, Pi.one_apply, mul_one]
  · rw [indicator_of_notMem (mt mem_preimage.mp h), indicator_of_notMem h, mul_zero]

private lemma measset (t : Triple) : MeasurableSet ((abs : ℝ → ℝ) ⁻¹' diameter t) :=
  measurableSet_Ioo.preimage continuous_id.abs.measurable

private lemma integrable_cost (hX : 0 < X) (t : Triple) {a b : ℝ} :
    IntegrableOn (cost X t) (Ioc a b) :=
  Integrable.indicator (continuous_weight hX).integrableOn_Ioc
    (measset t)

private lemma cost_integral (hX : 0 < X) (ht : t ∈ triples X) :
    (∫ x in Ioc (-1) 1, cost X t x) ≤ 2 * (2 / t.1) := by
  obtain ⟨hk, hp, -⟩ := data ht
  have hk' : (0:ℝ) < t.1 := by positivity
  rw [even_integral (integrable_cost hX t) (by simp [cost_eq ht, weight])]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [cost, setIntegral_indicator (measset t)]
  have hi : IntegrableOn (weight X) (diameter t) :=
    (continuous_weight hX).integrableOn_Ioc.mono_set Ioo_subset_Ioc_self
  calc
    _ ≤ ∫ x in diameter t, weight X x := by
      apply setIntegral_mono_set hi (.of_forall fun x => (weight_pos hX x).le)
      exact .of_forall fun x hx => abs_of_pos hx.1.1 ▸ mem_preimage.mp hx.2
    _ ≤ ∫ _ in diameter t, spanD t / (t.1:ℝ) := by
      refine setIntegral_mono_on hi
        (continuous_const.integrableOn_Ioc.mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo (fun x hx => ?_)
      rw [weight, ← inv_div (t.1:ℝ)]
      exact inv_anti₀ (by positivity)
        (hx.1.le.trans (le_add_of_le_of_nonneg (le_abs_self _) (by positivity)))
    _ = _ := by
      rw [setIntegral_const, diameter, Real.volume_real_Ioo_of_le (by gcongr; linarith),
        smul_eq_mul]
      field_simp
      ring

/-! Counting bound and integrated pointwise estimate. -/

lemma count_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
    IntegrableOn (fun x => weight X x * count X 2 x) (Ioc (-1) 1) ∧
    (∫ x in Ioc (-1) 1, weight X x * count X 2 x) ≤ C * r X := by
  obtain ⟨A, hA, h⟩ := triples_sum
  refine ⟨10+2*A, by positivity, fun X hX => ?_⟩
  have hp := zero_lt_one.trans_le hX
  have e (x) : weight X x * count X 2 x = weight X x + ∑ t ∈ triples X, cost X t x := by
    rw [count, _root_.ite_eq_left le_rfl, mul_add, mul_one, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ ht => (cost_eq ht x).symm)
  have hw : IntegrableOn (weight X) (Ioc (-1) 1) := (continuous_weight hp).integrableOn_Ioc
  have hi : IntegrableOn (fun x => ∑ t ∈ triples X, cost X t x) (Ioc (-1) 1) :=
    integrable_finsetSum _ fun t _ => integrable_cost hp t
  simp only [e]
  refine ⟨hw.add hi, ?_⟩
  rw [integral_add hw hi, integral_finsetSum _ (fun t _ => integrable_cost hp t),
    add_mul, mul_assoc]
  apply add_le_add
  · refine (weight_integral hX).trans ?_
    have hr : 1 ≤ r X := r_one.symm.trans_le (r_le zero_le_one hX)
    have hl : Real.log X ≤ r X / (1/4) := Real.log_le_rpow_div hp.le (by norm_num)
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (h X hp.le) zero_le_two)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ ht => cost_integral hp ht

lemma pos_low (hX : 0 < X) (x : ℝ) : 0 < (low X x).im := by
  rw [im_low]; positivity

lemma continuous_low (X : ℝ) : Continuous (low X) := by unfold low; fun_prop

variable {G : ℂ → ℂ → ℂ} {s : ℂ}

lemma continuous_low_G (hg : Solution G) (hs : s ∈ strip) (hX : 0 < X) :
    Continuous (fun x => G s (low X x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hg.analytic hs (pos_low hX x)).continuousAt.comp (continuous_low X).continuousAt

lemma integrable_low (hg : Solution G) (hs : s ∈ strip) (hX : 0 < X) :
    IntegrableOn (fun x => weight X x * ‖G s (low X x)‖) (Ioc (-1) 1) :=
  ((continuous_weight hX).mul (continuous_low_G hg hs hX).norm).integrableOn_Ioc

lemma integral_low (hg : Solution G) {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ strip) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ X : ℝ, 1 ≤ X →
    (∫ x in Ioc (-1) 1, weight X x * ‖G s (low X x)‖) ≤ C * √X * (1 + Real.log X) := by
  obtain ⟨A, hA, ha⟩ := pointwise hg hK hsub
  obtain ⟨B, hB, hb⟩ := count_integral
  refine ⟨A*(4+B), by positivity, fun s hs X hX => ?_⟩
  obtain ⟨ic, bound⟩ := hb X hX
  have hp := zero_lt_one.trans_le hX
  have iw : IntegrableOn (fun x => 2*r X * weight X x) (Ioc (-1) 1) :=
    Integrable.const_mul (continuous_weight hp).integrableOn_Ioc _
  have hr := r_pos hp
  calc
    _ ≤ ∫ x in Ioc (-1) 1, A*r X * (2*r X * weight X x + weight X x * count X 2 x) := by
      refine setIntegral_mono_on (integrable_low hg (hsub hs) hp)
        (Integrable.const_mul (iw.add ic) _) measurableSet_Ioc (fun x hx => ?_)
      refine (mul_le_mul_of_nonneg_left (ha s hs X x hX (abs_le.mpr ⟨hx.1.le, hx.2⟩))
        (weight_pos hp x).le).trans (le_of_eq ?_)
      ring
    _ ≤ A*r X * (2*r X * (2*(1+Real.log X)) + B*r X * (1+Real.log X)) := by
      rw [integral_const_mul, integral_add iw ic, integral_const_mul]
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (weight_integral hX) (by positivity))
        (bound.trans (le_mul_of_one_le_right (by positivity) ?_))) (by positivity)
      exact le_add_of_nonneg_right (Real.log_nonneg hX)
    _ = _ := by
      have e : √X = r X * r X := by
        rw [Real.sqrt_eq_rpow, r, ← Real.rpow_add hp]
        norm_num
      rw [e]; ring

/-! Summing extracted coefficients by a geometric progression. -/

open ModularBuild (continuous_q q_ne eq_of_q norm_q)

private lemma denominator :
    ∃ δ : ℝ, 0 < δ ∧ ∀ X x : ℝ, 1 ≤ X → |x| ≤ 1 →
    δ * (|x| + X⁻¹) ≤ ‖1 - q (low X x)‖ := by
  have hd : HasDerivAt q (π * I) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℂ)).const_mul (π*I)).cexp
  have hc : Continuous (dslope q 0) :=
    continuousOn_univ.mp ((continuousOn_dslope univ_mem).mpr
      ⟨continuous_q.continuousOn, hd.differentiableAt⟩)
  let box := Icc (-1) 1 ×ℂ Icc 0 1
  have hb : IsCompact box := isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨w, hw, hm⟩ := hb.exists_isMinOn ⟨0, by simp [box, mem_reProdIm]⟩ hc.norm.continuousOn
  let d := ‖dslope q 0 w‖
  have hp : 0 < d := by
    refine norm_pos_iff.mpr fun h => ?_
    have he := sub_smul_dslope q 0 w
    rw [h, smul_zero] at he
    have e := eq_of_q (abs_le.mpr hw.1) (by simp) (sub_eq_zero.mp he.symm)
    rw [e, dslope_same, hd.deriv] at h
    exact mul_ne_zero (by exact_mod_cast Real.pi_pos.ne') I_ne_zero h
  refine ⟨d/2, half_pos hp, fun X x hX hx => ?_⟩
  have h0 := zero_lt_one.trans_le hX
  have hz : low X x ∈ box := by
    unfold box
    rw [mem_reProdIm, re_low, im_low]
    exact ⟨abs_le.mp hx, by positivity, inv_le_one_of_one_le₀ hX⟩
  rw [norm_sub_rev, ← show q 0 = 1 by simp [q],
    ← sub_smul_dslope, sub_zero, norm_smul]
  have h1 : (|x| + X⁻¹)/2 ≤ ‖low X x‖ := by
    have h1 := abs_re_le_norm (low X x)
    have h2 := im_le_norm (low X x)
    rw [re_low] at h1
    rw [im_low] at h2
    linarith
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul h1 (hm hz) hp.le (norm_nonneg _)

private def geom (z : ℂ) (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, (q z)⁻¹ ^ n

private lemma mul_geom (z : ℂ) (N : ℕ) :
    (1 - q z) * geom z N = (q z)⁻¹ ^ N - 1 := by
  unfold geom
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih,
      pow_succ', sub_mul, ← mul_assoc (q z), mul_inv_cancel₀ (q_ne z)]
    ring

private lemma geom_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X x : ℝ, 1 ≤ X → |x| ≤ 1 →
    ‖geom (low X x) ⌊X⌋₊‖ ≤ C * weight X x := by
  obtain ⟨δ, hδ, hd⟩ := denominator
  refine ⟨(rexp π+1)/δ, by positivity, fun X x hX hx => ?_⟩
  have h0 := zero_lt_one.trans_le hX
  rw [weight, ← div_eq_mul_inv, div_div, le_div_iff₀' (by positivity)]
  apply (mul_le_mul_of_nonneg_right (hd X x hX hx) (norm_nonneg _)).trans
  rw [← norm_mul, mul_geom]
  refine (norm_sub_le ..).trans (add_le_add ?_ (by simp))
  rw [norm_pow, norm_inv, norm_q, im_low, neg_mul, ← Real.exp_neg, neg_neg,
    ← Real.exp_nat_mul, Real.exp_le_exp, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ h0,
    mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le h0.le) Real.pi_pos.le

private lemma coeff_sum (hg : Solution G) (hs : s ∈ strip) (hX : 0 < X) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, alpha s n =
      (1/2 : ℂ) * ∫ x in Ioc (-1) 1, geom (low X x) N * G s (low X x) := by
  have hc : Continuous (fun x => (q (low X x))⁻¹) :=
    (continuous_q.comp (continuous_low X)).inv₀ (fun _ => q_ne _)
  simp only [geom, Finset.sum_mul]
  rw [integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun n _ => coeff hg hs (inv_pos.mpr hX) n
  · exact fun n _ => ((hc.pow n).mul (continuous_low_G hg hs hX)).integrableOn_Ioc

lemma expansion (hg : Solution G) : Expansion G where
  toSolution := hg
  series hs hz := series hg hs hz
  rapid hs := rapid hg hs
  cumulative {K} hK hsub := by
    obtain ⟨A, hA, ha⟩ := geom_bound
    obtain ⟨B, hB, hb⟩ := integral_low hg hK hsub
    refine ⟨A * B, mul_pos hA hB, fun s hs X hX => ?_⟩
    have hp := zero_lt_one.trans_le hX
    rw [coeff_sum hg (hsub hs) hp, norm_mul]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
    refine (norm_integral_le_of_norm_le
      (Integrable.const_mul (integrable_low hg (hsub hs) hp) A) ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ha X x hX (abs_le.mpr ⟨hx.1.le, hx.2⟩)) (norm_nonneg _)
    · rw [integral_const_mul, mul_assoc A B, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb s hs X hX) hA.le

end Fourier
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

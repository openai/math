module

public import OAI.Probability.Langlands.Quantile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.Quantile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The fee uses exponential product moment in increasing quantile coupling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.Lower

open Probability Probability.Langlands

open _root_.MeasureTheory Real Set

variable {X : Type} [Finite X] (p Y : X → ℝ)

def law' : Measure ℝ :=
  ∑ᶠ i, ENNReal.ofReal (p i) • Measure.dirac (Y i)


variable {p} (hp : ∀ i, 0 ≤ p i) (hp' : ∑ᶠ i, p i = 1)

include hp hp' in
lemma prob : IsProbabilityMeasure (law' p Y) := by
  let := Fintype.ofFinite X
  rw [isProbabilityMeasure_iff, law', finsum_eq_sum_of_fintype, Measure.finsetSum_apply]
  rw [finsum_eq_sum_of_fintype] at hp'
  simp [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i), hp']

include hp in
lemma law_tail (t : ℝ) : (law' p Y).real (Ioi t) = tail p Y t := by
  let := Fintype.ofFinite X
  rw [Measure.real, law', finsum_eq_sum_of_fintype, Measure.finsetSum_apply,
    tail, finsum_eq_sum_of_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t < Y i <;>
      simp [h,ENNReal.toReal_ofReal (hp i)]
  · intro i _
    by_cases h : t < Y i <;> simp [h]

def E (u : ℝ) := -log (1-u)

/-- Inverse of exponential CDF. -/
lemma exp_quantile (u t : ℝ) (hu : u ∈ Ioo 0 1) :
    E u ≤ t ↔ u ≤ max 0 (1 - exp (-t)) := by
  rw [le_max_iff, or_iff_right (not_le.mpr hu.1), le_sub_comm,
    ← le_log_iff_exp_le (sub_pos.mpr hu.2)]
  dsimp [E]
  exact neg_le

lemma integral_E {a : ℝ} (ha : a ≤ 1) :
    ∫ u in Ioo a 1, E u = (1-a) * (1 - log (1-a)) := by
  unfold E
  rw [← integral_Ioc_eq_integral_Ioo, integral_neg, ← intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_comp_sub_left, integral_log, sub_self]
  ring

lemma E_integrable : IntegrableOn E (Ioo 0 1) := by
  by_contra h
  have hu := integral_undef h
  rw [integral_E zero_le_one] at hu
  simp at hu

include hp hp'

lemma payoff (hY : ∀ i, 0 ≤ Y i) :
    let payout := fun r => Langlands.quantile (law' p Y) r * E r
    let dens := fun t => tail p Y t * (1 - log (tail p Y t))
    IntegrableOn payout (Ioo 0 1) ∧ IntegrableOn dens (Ioi 0) ∧
    Psi.quantile p Y = ∫ r in Ioo 0 1, payout r := by
  let μ := law' p Y
  let : IsProbabilityMeasure μ := prob Y hp hp'
  let Q := Langlands.quantile μ
  have Q₀ r : 0 ≤ Q r := by
    by_cases hr : r ∈ Ioo 0 (μ.real univ)
    · by_contra! h
      have hpct := (quantile_le_iff hr).mp (show Q r ≤ Q r from le_rfl)
      have htr : tail p Y (Q r) = 1 := by simp [tail, fun i => h.trans_le (hY i), hp']
      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, law_tail Y hp, htr,
        probReal_univ, sub_self] at hpct
      exact not_le.mpr hr.1 hpct
    · exact (quantile_of_notMem hr).ge
  obtain ⟨M,hM⟩ : BddAbove (insert 0 (range Y)) := ((finite_range Y).insert _).bddAbove
  have hQ r : Q r ≤ M := by
    by_cases hr : r ∈ Ioo 0 (μ.real univ)
    · apply (quantile_le_iff hr).mpr
      have htr : tail p Y M = 0 := by simp [tail, fun i => not_lt.mpr (hM
        (mem_insert_of_mem 0 (mem_range_self i)))]

      rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, law_tail Y hp, htr, sub_zero]
      exact hr.2.le
    · exact (quantile_of_notMem hr).le.trans (hM (mem_insert ..))
  let A := volume.restrict (Ioo (0:ℝ) 1)
  let B := volume.restrict (Ioi (0:ℝ))
  let F t r := if t < Q r then E r else 0
  have hF : Integrable (Function.uncurry F) (B.prod A) := by
    let g := (Iio M).indicator (fun _ => (1:ℝ))
    have hg : Integrable g B := by
      rw [integrable_indicator_iff measurableSet_Iio]
      refine integrableOn_const ?_
      rw [Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioi]
      simp
    refine (hg.mul_prod E_integrable).mono ?_ (ae_of_all _ fun ⟨t,r⟩ => ?_)
    · exact (Measurable.ite (measurableSet_lt measurable_fst
        ((measurable_quantile μ).comp measurable_snd))
        ((measurable_const.sub measurable_snd).log.neg)
        measurable_const).aestronglyMeasurable
    · by_cases h : t < Q r
      · simp [F,h,g,h.trans_le (hQ r)]
      · simp [F,h]; positivity
  intro payout dens
  have col : payout = fun r => ∫ t, F t r ∂B := by
    ext r
    change Q r * _ = ∫ t in Ioi 0, (Iio (Q r)).indicator (fun _ => E r) t
    rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, setIntegral_const]
    simp [Measure.real, ENNReal.toReal_ofReal (Q₀ _)]

  have row : dens = fun t => ∫ r, F t r ∂A := by
    ext t
    let a := μ.real (Iic t)
    have hae : F t =ᵐ[A] (Ioi a).indicator E := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      rw [indicator_apply]
      unfold F Q
      have hr' : r ∈ Ioo 0 (μ.real univ) := by simpa using hr
      simp only [lt_quantile_iff hr', mem_Ioi, a]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
      Ioo_inter_Ioi, max_eq_right (show 0 ≤ a from measureReal_nonneg),
      integral_E measureReal_le_one]
    have he : 1-a = tail p Y t := by
      rw [← law_tail Y hp, ← compl_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ]
    rw [he]
  change _ ∧ _ ∧ ∫ t, dens t ∂B = ∫ r, payout r ∂A
  rw [row,col]
  exact ⟨hF.integral_prod_right, hF.integral_prod_left, integral_integral_swap hF⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Psi.Lower

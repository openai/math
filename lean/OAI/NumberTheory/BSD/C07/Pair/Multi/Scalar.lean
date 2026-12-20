module
public import OAI.NumberTheory.BSD.C07.Pair.Simplex
public import OAI.NumberTheory.HeckeWeil.AR.LatticeDefs
import OAI.NumberTheory.RankCircuits.Cash
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral calculations for the multi-pair proof
-/

public section
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory Filter
open scoped Topology
namespace OAI.NumberTheory.BSD.C07.Multi

section

variable {L : Type*} [RankLat L] {Z : ℝ → L}

lemma int_len (hz : Antitone Z) (a b : ℝ) :
    IntervalIntegrable (fun q => len (Z q)) volume a b :=
  Antitone.intervalIntegrable (fun _ _ h => len_mono (hz h))

lemma integral_len_inf_add_sup {Z' : ℝ → L} (hz : Antitone Z)
    (hz' : Antitone Z') (a b : ℝ) :
    (∫ q in a..b, len (Z q ⊓ Z' q)) + (∫ q in a..b, len (Z q ⊔ Z' q)) =
      (∫ q in a..b, len (Z q)) + (∫ q in a..b, len (Z' q)) := by
  have hinf : Antitone fun q => Z q ⊓ Z' q :=
    fun _ _ h => inf_le_inf (hz h) (hz' h)
  have hsup : Antitone fun q => Z q ⊔ Z' q :=
    fun _ _ h => sup_le_sup (hz h) (hz' h)
  rw [← intervalIntegral.integral_add (int_len hinf a b) (int_len hsup a b),
    ← intervalIntegral.integral_add (int_len hz a b) (int_len hz' a b)]
  simp only [len_val]

lemma tendsto_integral_len (hz : Antitone Z) (h : ℝ)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => ∫ q in δ n..h, len (Z q)) atTop
      (𝓝 (∫ q in 0..h, len (Z q))) := by
  have hc : Continuous fun a => ∫ q in a..h, len (Z q) := by
    simp_rw [intervalIntegral.integral_symm h]
    exact (intervalIntegral.continuous_primitive (int_len hz) h).neg
  exact (hc.tendsto 0).comp hδ

end

/-- Integral of age clamped at the budget: agrees with the primitive
in the single-pair formula. -/
lemma integral_clipped (e l r h : ℝ) (hl : 0 < l) (hr : 0 ≤ r) (he : e ≤ h) :
    (∫ q in 0..h, min r (max ((e-q)/l) 0)) =
      ((max e 0)^2 - (max (e-l*r) 0)^2)/(2*l) := by
  have int (x : ℝ) : IntervalIntegrable (fun q => simplex 1 (x-q)) volume 0 h :=
    Antitone.intervalIntegrable (fun _ _ ht =>
      simplex_monotone _ (sub_le_sub_left ht _))
  calc
    _ = ∫ q in 0..h, (simplex 1 (e-q) - simplex 1 (e-l*r-q))/l := by
      apply intervalIntegral.integral_congr
      intro q _
      dsimp only
      rw [simplex_one, simplex_one]
      cash
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (int _) (int _),
        integral_simplex_step _ he, integral_simplex_step _ (by cash),
        simplex_eq (by decide), simplex_eq (by decide)]
      norm_num
      ring

lemma integral_age_zero (μ : Measure ℝ)
    (e l r : ℝ) (hl : 0 < l) :
    (∫ u in Ioc 0 r, simplex 0 (e-l*u) ∂μ) =
      μ.real (Ioc 0 (min r (max (e/l) 0))) := by
  have hset : Ioc 0 r ∩ Iic (e/l) = Ioc 0 (min r (max (e/l) 0)) := by
    ext u
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    simp only [le_min_iff, le_max_iff]
    grind

  have hfun (u : ℝ) :
      simplex 0 (e-l*u) = (Iic (e/l)).indicator (fun _ => (1:ℝ)) u := by
    rw [simplex_zero, indicator_apply]
    simp only [mem_Iic]
    simp only [sub_nonneg, le_div_iff₀ hl, mul_comm l u]
  simp_rw [hfun]
  rw [setIntegral_indicator measurableSet_Iic, hset, setIntegral_const,
    smul_eq_mul, mul_one]

lemma integral_age_step (μ : Measure ℝ) [IsFiniteMeasure μ]
    (n : ℕ) (e l r H : ℝ) (hl : 0 ≤ l) (hH : 0 ≤ H) (he : e ≤ H) :
    (∫ q in 0..H, ∫ u in Ioc 0 r, simplex n (e-q-l*u) ∂μ) =
      ∫ u in Ioc 0 r, simplex (n+1) (e-l*u) ∂μ := by
  rw [intervalIntegral.integral_of_le hH, integral_integral_swap]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    simp_rw [sub_right_comm e _ (l*u)]
    rw [← intervalIntegral.integral_of_le hH,
      integral_simplex_step _ (by cash [hu.1])]
  · change Integrable (fun x : ℝ × ℝ => simplex n (e-x.1-l*x.2)) _
    have hm : Measurable fun x : ℝ × ℝ => simplex n (e-x.1-l*x.2) :=
      (simplex_measurable n).comp (by fun_prop :
        Measurable (fun x : ℝ × ℝ => e-x.1-l*x.2))
    apply Integrable.of_bound hm.aestronglyMeasurable (simplex n e)
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (simplex_nonneg ..)]
    exact simplex_monotone _ (by cash [hx.1.1, hx.2.1])

end OAI.NumberTheory.BSD.C07.Multi

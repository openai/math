module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS.Gaussian

/-!
# Convergence and partial sums in the contour integral
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

open Complex Filter Topology Set

open MeasureTheory
open scoped Real

namespace Factors

variable {V Q : ℂ → ℂ} {c B : ℝ}
variable (h : Factors V B Q) (hc : c - 1/2 < min B 1)

section

variable (hc' : 1/2 ≤ c)
include h hc hc'

lemma continuous : Continuous (fun y => V (rail c y)) := by
  have g : Continuous (fun y => Q (rail c y) * Xi (rail c y)) := by
    apply continuous_rail (f := fun z => Q z * Xi z)
    intro z hz
    have zm : z ∈ box c := show z.re ∈ Icc _ _ by rw [hz]; constructor <;> linarith
    exact (h.analytic hc z zm).continuousAt.mul (anaXi _).continuousAt
  exact g.congr (fun y => (h.eq hc _ (rail_mem hc' y)).symm)

private lemma envelope :
    Integrable (fun y => ‖V (rail c y)‖ * (1 + ‖rail c y‖)) := by
  obtain ⟨M, _, g⟩ := h.rapid hc 3
  apply (integrable_inv_one_add_sq.const_mul M).mono' _
  · refine .of_forall fun y => ?_
    rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have t := abs_im_le_norm (rail c y)
    rw [rail_im] at t
    grw [show 1 + y^2 ≤ (1 + ‖rail c y‖)^2 by nlinarith [sq_abs y, abs_nonneg y]]
    rw [mul_assoc, ← pow_succ', mul_comm]
    exact g _ (rail_mem hc' y)
  · exact ((h.continuous hc hc').norm.mul (by unfold rail; fun_prop)).aestronglyMeasurable

lemma integrable :
    Integrable (fun y => V (rail c y)) :=
  (h.envelope hc hc').mono' (h.continuous hc hc').aestronglyMeasurable
    (.of_forall fun _ => le_mul_of_one_le_right (norm_nonneg _) (by simp))

end

variable (hc' : 1 < c)
include h hc hc'

omit h hc hc' in
private lemma gauss_tendsto (z : ℂ) : Tendsto (fun η => gauss η z) (𝓝[>] 0) (𝓝 1) := by
  have ct : ContinuousAt (fun η => gauss η z) 0 := by unfold gauss; fun_prop
  simpa [gauss] using ct.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi _))

private lemma integral_eq (d : Slice) :
    (∫ y, V (rail c y) * series d.b (rail c y)) = 2 * π * V d.s := by
  let F (y : ℝ) := V (rail c y) * series d.b (rail c y)
  obtain ⟨_, b⟩ := d.cancel
  have s : Continuous (fun y => series d.b (rail c y)) :=
    continuous_rail (fun z hz => (b.analyticAt_series (hz.symm ▸ hc')).continuousAt)
  have fc : Continuous F := (h.continuous hc (by linarith)).mul s
  obtain ⟨A, hA, bnd⟩ := b.bounds hc'
  have fi : Integrable F := by
    refine ((h.envelope hc (by linarith)).const_mul A).mono' fc.aestronglyMeasurable
      (.of_forall fun y => ?_)
    unfold F
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (bnd _ (rail_re c y).ge).1 (norm_nonneg _)
  have lim : Tendsto (fun η => ∫ y, gauss η (rail c y) * F y) (𝓝[>] 0) (𝓝 (∫ y, F y)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (fi.norm.const_mul (Real.exp ((c-1/2)^2))) ?_
    · refine .of_forall fun η => ?_
      have k := continuous_rail (c := c) (fun z _ => (gauss_an η z).continuousAt)
      exact (k.mul fc).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η he
      refine .of_forall fun y => ?_
      rw [norm_mul, gauss_norm, rail_re]
      gcongr 2
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) he.1.le).trans
        (mul_le_of_le_one_left (sq_nonneg _) he.2)
    · exact .of_forall fun y => by
        simpa using (gauss_tendsto (rail c y)).mul_const (F y)
  apply tendsto_nhds_unique lim
  rw [← one_mul (V d.s)]
  refine (((gauss_tendsto d.s).mul_const _).const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η he
  exact (regularized d h hc hc' he).symm

private lemma integrable_dpow {x : ℝ} (hx : 0 < x) :
    Integrable (fun y => V (rail c y) * dpow (rail c y) x) := by
  refine ((h.integrable hc (by linarith)).norm.mul_const (x ^ (-(c/2)))).mono' ?_
    (.of_forall fun y => ?_)
  · apply AEStronglyMeasurable.mul (h.continuous hc (by linarith)).aestronglyMeasurable
    simp only [dpow, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne')]
    apply Continuous.aestronglyMeasurable
    unfold rail; fun_prop
  · rw [norm_mul, dpow, norm_cpow_eq_rpow_re_of_pos hx, neg_re, div_ofNat_re, rail_re]

lemma reconstruction (d : Slice) {f : ℝ → ℂ}
    (four : ∀ x, 0 < x → (∫ y, V (rail c y) * dpow (rail c y) x) = 2 * π * f x) :
    Tendsto (fun X : ℝ => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, f n * d.b n) atTop (𝓝 (V d.s)) := by
  obtain ⟨_, b⟩ := d.cancel
  let F (X y : ℝ) := V (rail c y) * sectionSum d.b X (rail c y)
  let g (n : ℕ) (y : ℝ) := (V (rail c y) * dpow (rail c y) n) * d.b n
  have e (X) : F X = fun y => ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, g n y := by
    ext1; simp [F, sectionSum, Finset.mul_sum, g, mul_assoc]
  have gi (N n) (hn : n ∈ Finset.Icc 1 N) : Integrable (g n) :=
    (h.integrable_dpow hc hc' (by exact_mod_cast (Finset.mem_Icc.mp hn).1)).mul_const _
  have lim : Tendsto (fun X => ∫ y, F X y) atTop (𝓝 (2 * π * V d.s)) := by
    obtain ⟨A, hA, bnd⟩ := b.bounds hc'
    rw [← h.integral_eq hc hc' d]
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      ((h.envelope hc (by linarith)).const_mul A) ?_
    · refine .of_forall fun X => ?_
      rw [e X]
      exact (integrable_finsetSum _ (gi _)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop 1] with X hX
      refine .of_forall fun y => ?_
      unfold F
      rw [norm_mul, mul_left_comm A]
      exact mul_le_mul_of_nonneg_left ((bnd _ (rail_re c y).ge).2 X hX) (norm_nonneg _)
    · exact .of_forall fun y =>
        (b.tendsto_series (by simpa using hc' : 1 < (rail c y).re)).const_mul _
  have ne : (2:ℂ) * π ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← inv_mul_cancel_left₀ ne (V d.s)]
  refine (lim.const_mul _).congr fun X => ?_
  rw [e X, integral_finsetSum _ (gi _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have np : (0:ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  unfold g
  rw [integral_mul_const, four _ np, mul_assoc _ (f _), inv_mul_cancel_left₀ ne]

end Factors
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.BRS

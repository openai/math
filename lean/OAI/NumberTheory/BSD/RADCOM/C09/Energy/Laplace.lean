module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Laplace values for integrated explicit formula

Take at `s=2,4,...`. The value is scaled by `s²`. We also prove
moment uniqueness, to invert a continuous function from these values.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

/-- Laplace integral, normalized for integration twice. -/
structure Lap (s : ℝ) (f : ℝ → ℝ) (v : ℝ) : Prop where
  continuous : Continuous f
  int : IntegrableOn (fun x => f x * exp (-s*x)) (Ioi 0)
  eq : (∫ x in Ioi (0 : ℝ), f x * exp (-s*x)) = v / s^2

namespace Lap

variable {s v w : ℝ} {f g : ℝ → ℝ}

lemma of_pos (hs : 0 < s) (hv : 0 < v)
    (hc : Continuous f)
    (h : (∫ x in Ioi (0 : ℝ), f x * exp (-s*x)) = v / s^2) : Lap s f v := by
  refine ⟨hc, ?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact (by positivity : 0 < v / s^2).ne h

lemma add (hf : Lap s f v) (hg : Lap s g w) :
    Lap s (fun x => f x + g x) (v+w) := by
  refine ⟨hf.continuous.add hg.continuous, ?_, ?_⟩
  · simp_rw [add_mul]
    exact hf.int.add hg.int
  · simp_rw [add_mul]
    rw [integral_add hf.int hg.int, hf.eq, hg.eq, add_div]


lemma sub (hf : Lap s f v) (hg : Lap s g w) :
    Lap s (fun x => f x - g x) (v-w) := by
  refine ⟨hf.continuous.sub hg.continuous, ?_, ?_⟩
  · simp_rw [sub_mul]
    exact hf.int.sub hg.int
  · simp_rw [sub_mul]
    rw [integral_sub hf.int hg.int, hf.eq, hg.eq, sub_div]

lemma const_mul (hf : Lap s f v) (c : ℝ) : Lap s (fun x => c * f x) (c*v) := by
  refine ⟨continuous_const.mul hf.continuous, ?_, ?_⟩
  · simp_rw [mul_assoc]
    exact hf.int.const_mul _
  · simp_rw [mul_assoc]
    rw [integral_const_mul, hf.eq, mul_div_assoc]

lemma div (hf : Lap s f v) (c : ℝ) : Lap s (fun x => f x / c) (v / c) := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

lemma congr (hf : Lap s f v) (hc : Continuous g) (he : EqOn f g (Ioi 0)) (hw : v = w) :
    Lap s g w := by
  have h : (fun x => f x * exp (-s*x)) =ᵐ[volume.restrict (Ioi 0)] (fun x => g x * exp (-s*x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [he hx]
  exact ⟨hc, hf.int.congr h, by rw [← integral_congr_ae h, hf.eq, hw]⟩


lemma tsum {ι : Type*} [Countable ι] (hs : 1 < s) {f : ι → ℝ → ℝ} {b v : ι → ℝ}
    (h : ∀ i, Lap s (f i) (v i))
    (hb : Summable b) (hf : ∀ i x, |f i x| ≤ b i * exp |x|)
    (hw : HasSum v w) :
    Lap s (fun x => ∑' i, f i x) w := by
  have hc : Continuous (fun x => ∑' i, f i x) := by
    have : Continuous (fun x => ∑' i, f i x / exp |x|) := by
      refine continuous_tsum (fun i => (h i).continuous.div (by fun_prop)
        (fun x => by positivity)) hb fun i x => ?_
      rw [norm_div, Real.norm_of_nonneg (exp_pos _).le, div_le_iff₀ (exp_pos _)]
      exact hf i x
    simp_rw [tsum_div_const] at this
    exact (this.mul (by fun_prop : Continuous (fun x => exp |x|))).congr fun _ =>
      div_mul_cancel₀ _ (exp_ne_zero _)
  let a (i : ι) (x : ℝ) := f i x * exp (-s*x)
  let B (i : ι) (x : ℝ) := b i * exp ((1-s)*x)
  have hsB (x : ℝ) : Summable (fun i => B i x) := hb.mul_right _
  have hiB : IntegrableOn (fun x => ∑' i, B i x) (Ioi 0) := by
    simp_rw [B, tsum_mul_right]
    exact (integrableOn_exp_mul_Ioi (by linarith : 1-s < 0) _).const_mul _

  have haB (i : ι) {x : ℝ} (hx : x ∈ Ioi 0) : ‖a i x‖ ≤ B i x := by
    unfold a B
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_right (hf i x) (exp_pos _).le).trans ?_
    rw [mul_assoc, ← exp_add, abs_of_pos hx, show x + -s*x = (1-s)*x by ring]
  have hm (x : ℝ) : Summable (fun i => f i x) :=
    (hb.mul_right (exp |x|)).of_norm_bounded (fun i => hf i x)
  refine ⟨hc, hiB.mono' (hc.mul (by fun_prop)).aestronglyMeasurable ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm ((hm x).mul_right _).norm).trans
      (Summable.tsum_le_tsum (fun i => haB i hx) ((hm x).mul_right _).norm (hsB x))
  · refine HasSum.unique (L := .unconditional _) (f := fun i => ∫ x in Ioi (0 : ℝ), a i x) ?_ ?_
    · refine hasSum_integral_of_dominated_convergence B (fun i => (h i).int.1)
        (fun i => ?_) (ae_of_all _ hsB) hiB
        (ae_of_all _ fun x => (hm x).hasSum.mul_right _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using haB i hx
    · exact (hw.div_const _).congr_fun (fun i => (h i).eq)

lemma exponential (hs : 0 < s) {r : ℝ} (hr : r < s) :
    Lap s (fun x => exp (r*x)) (s^2/(s-r)) := by
  have hsr := sub_pos.mpr hr
  refine of_pos hs (by positivity) (by fun_prop) ?_
  simp_rw [← exp_add, ← add_mul, ← sub_eq_add_neg]
  rw [integral_exp_mul_Ioi (sub_neg.mpr hr), mul_zero, exp_zero, ← neg_sub s r]
  field_simp

lemma one (hs : 0 < s) : Lap s (fun _ => 1) s := by
  simpa [sq, hs.ne'] using exponential hs hs

lemma linear (hs : 0 < s) : Lap s (fun x => x) 1 := by
  refine of_pos hs one_pos continuous_id ?_
  have hg : Gamma 2 = 1 := by simp
  have := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<2) hs
  norm_num [hg, neg_mul] at this ⊢
  simpa using this

lemma square (hs : 0 < s) : Lap s (fun x => x^2 / 2) (1/s) := by
  refine of_pos hs (by positivity) (by fun_prop) ?_
  have hg : Gamma 3 = 2 := by simp
  have := integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0:ℝ)<3) hs
  norm_num [hg] at this
  simp_rw [div_mul_eq_mul_div, neg_mul]
  rw [integral_div, this]
  field_simp


lemma ramp (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    Lap s (fun x => max (x-y) 0) (exp (-s*y)) := by
  refine of_pos hs (exp_pos _) (by fun_prop) ?_
  rw [← integral_indicator measurableSet_Ioi, ← integral_add_right_eq_self _ y]
  have h (x : ℝ) :
      (Ioi 0).indicator (fun u => max (u-y) 0 * exp (-s*u)) (x+y) =
      (Ioi 0).indicator (fun x => x * exp (-s*x) * exp (-s*y)) x := by
    rcases le_or_gt x 0 with hx|hx
    · simp [indicator, hx.not_gt, max_eq_right hx]
    · rw [indicator_of_mem (mem_Ioi.mpr (add_pos_of_pos_of_nonneg hx hy)),
        indicator_of_mem (mem_Ioi.mpr hx), add_sub_cancel_right, max_eq_left hx.le,
        mul_add, exp_add, mul_assoc]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioi, integral_mul_const, (linear hs).eq]
  ring

lemma cosine (hs : 0 < s) (t : ℝ) :
    Lap s (fun x => cos (t*x)) (s^2 * s / (s^2 + t^2)) := by
  refine of_pos hs (by positivity) (by fun_prop) ?_
  let z : ℂ := ⟨-s, t⟩
  have hz : z.re < 0 := neg_lt_zero.mpr hs
  have h := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  rw [integral_exp_mul_complex_Ioi hz] at h
  calc
    _ = (-1 / z).re := by simpa [z, Complex.exp_re, mul_comm] using h
    _ = _ := by
      rw [Complex.div_re]
      simp [Complex.normSq_apply, z, ← sq]
      field_simp

/-- Uniqueness from Laplace values at positive even integers. -/
lemma zero_of_moments (h : ∀ n : ℕ, Lap (2 * ((n:ℝ) + 1)) f 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = 0 := by
  let y (x : ℝ) := exp (-2*x)
  let F (x : ℝ) := f x * y x
  have cy : Continuous y := by unfold y; fun_prop
  have ym : ∀ᵐ x ∂(volume.restrict (Ioi 0)), y x ∈ Icc 0 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (by linarith)⟩
  have iF : IntegrableOn F (Ioi 0) := by simpa [F,y] using (h 0).int
  have int {g : ℝ → ℝ} (hg : Continuous g) :
      IntegrableOn (fun x => g (y x) * F x) (Ioi 0) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
    exact iF.bdd_mul (hg.comp cy).aestronglyMeasurable
      (ym.mono fun x hx => hC _ hx)
  have poly (p : Polynomial ℝ) : (∫ x in Ioi (0:ℝ), p.eval (y x) * F x) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp_rw [Polynomial.eval_add, add_mul]
      rw [integral_add (int p.continuous) (int q.continuous), ihp, ihq, add_zero]

    | monomial n a =>
      simp_rw [Polynomial.eval_monomial, y, F]
      have e (x : ℝ) :
          a * exp (-2*x)^n * (f x * y x) =
          a * (f x * exp (-(2 * ((n:ℝ)+1))*x)) := by
        rw [show -(2 * ((n:ℝ)+1))*x = -2*x + n*(-2*x) by ring, exp_add, exp_nat_mul]
        unfold y
        ring
      simp_rw [e]
      rw [integral_const_mul, (h n).eq, zero_div, mul_zero]
  have bound {g : ℝ → ℝ} (hg : Continuous g) :
      (∫ x in Ioi (0:ℝ), g (y x) * F x) ≤ 0 := by
    let b := ∫ x in Ioi (0:ℝ), ‖F x‖
    suffices h : ∀ ε : ℝ, 0 < ε → (∫ x in Ioi (0:ℝ), g (y x) * F x) ≤ ε * b by
      have hlim : Tendsto (fun ε : ℝ => ε * b) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          ((show Tendsto id (𝓝 (0:ℝ)) _ from tendsto_id).mul_const b))
      exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono h)
    intro ε he
    obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn ε he
    unfold b
    calc
      _ = ∫ x in Ioi (0:ℝ), g (y x) * F x - p.eval (y x) * F x := by
        rw [integral_sub (int hg) (int p.continuous), poly, sub_zero]
      _ ≤ ∫ x in Ioi (0:ℝ), ε * ‖F x‖ := by
        apply le_trans (le_abs_self _)
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (iF.norm.const_mul _) ?_
        filter_upwards [ym] with x hx
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul_of_nonneg_right (hp _ hx).le (norm_nonneg _)
      _ = _ := integral_const_mul _ _
  by_contra ht0
  obtain ⟨δ, hd, ht'⟩ := exists_between (show 0 < y t from exp_pos _)
  let g (u : ℝ) := max (u-δ) 0 * F (log (max u δ) / -2)
  have cF : Continuous F := (h 0).continuous.mul cy
  have cg : Continuous g := by
    unfold g
    have : ∀ u : ℝ, max u δ ≠ 0 := fun u => (hd.trans_le (le_max_right ..)).ne'
    fun_prop (disch := exact this _)
  have eval (x : ℝ) : g (y x) * F x = max (y x - δ) 0 * F x ^ 2 := by
    unfold g
    rcases le_total (y x) δ with hx|hx
    · simp [max_eq_right (sub_nonpos.mpr hx)]
    · rw [max_eq_left hx]
      unfold y
      rw [log_exp, mul_div_cancel_left₀ _ (by norm_num : (-2:ℝ) ≠ 0)]
      ring

  refine (bound cg).not_gt ((integral_pos_iff_support_of_nonneg_ae ?_ (int cg)).mpr ?_)
  · filter_upwards with x
    simp only [Pi.zero_apply, eval]
    positivity
  · have ho : IsOpen (Function.support fun x => g (y x) * F x) :=
      ((cg.comp cy).mul cF).isOpen_support
    rw [Measure.restrict_apply ho.measurableSet]
    refine (ho.inter isOpen_Ioi).measure_pos _ ?_
    refine mem_closure_iff.mp (show t ∈ closure (Ioi 0) by rw [closure_Ioi]; exact ht) _ ho ?_
    rw [Function.mem_support, eval]
    have hm : 0 < max (y t - δ) 0 := (sub_pos.mpr ht').trans_le (le_max_left ..)
    have hF : F t ≠ 0 := mul_ne_zero ht0 (hd.trans ht').ne'
    positivity

end Lap

end OAI.NumberTheory.BSD.RADCOM.C09.Energy

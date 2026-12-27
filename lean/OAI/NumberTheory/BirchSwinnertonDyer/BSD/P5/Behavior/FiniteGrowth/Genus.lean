module
public import Mathlib.Analysis.Normed.Group.Tannery
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Behavior.FiniteGrowth.Normal
public import Mathlib.Analysis.Polynomial.Basic


@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory InnerProductSpace Filter Real Asymptotics Laplacian Function Metric Set
open scoped Topology ContDiff

noncomputable section

open BSD.P3.Potential
namespace BSD.P5.Behavior

open BSDSpec.Track
namespace FiniteGrowth

variable {P : ℂ → ℝ} (h : FiniteGrowth P)
variable {x z w : ℂ} {k n : ℕ} {R : ℝ}

open Polynomial

variable {ρ : ℝ} {J K : ℂ[X]}

def Expansion (P : ℂ → ℝ) (k : ℕ) : Prop :=
  ∃ J : ℂ[X], IsProduct (regular P) (residue P) k J ∧
    J.eval 0 = (regular P 0 : ℂ)

include h in
lemma expansion_two : Expansion P 2 := by
  obtain ⟨J,_,h0,hrad⟩ := h.radial_two
  refine ⟨J, ⟨by rw [h0]; simp, fun z hz => ?_⟩, h0⟩
  have hn := h.normal_log (k := 2) (h.moment (by norm_num) h.slope_two (by norm_num))
  have e := tendsto_nhds_unique
    (h.radial_tsum (single hn hz) (fun _ hw => by rw [zero_log hw]; rfl))
    (hrad z hz)
  rw [e, centered, sub_zero]
  ring

lemma log_succ (b : ℂ → ℝ) (k w) (hz : b z = 0) :
    logTerm b (k+1) w z =
      logTerm b k w z + (b w / w^(k+1) / (k+1) * z^(k+1)).re := by
  by_cases he : z = w
  · subst z; simp [hz, logTerm]
  have hn := div_ne_one he
  rw [show (b w : ℂ) / w^(k+1) / (k+1) * z^(k+1) = b w * ((z/w)^(k+1)/(k+1)) by
        rw [div_pow]; ring,
    logTerm, logTerm, log_primary _ hn, log_primary _ hn, correction_succ,
    Complex.add_re, Complex.re_ofReal_mul]
  ring

include h

lemma shift_expansion (hs : Summable (invWeight P (k+1))) :
    Expansion P k ↔ Expansion P (k+1) := by
  let a (w : ℂ) := residue P w / w^(k+1)
  have ha : Summable a := hs.of_norm_bounded fun w => by simp [a, invWeight_nat]
  let D := C ((∑' w, a w) / (k+1)) * X^(k+1)
  have h0 : D.eval 0 = 0 := by simp [D]
  have shift' z (hz : residue P z = 0) :
      ∑' w, logTerm (residue P) (k+1) w z =
        ∑' w, logTerm (residue P) k w z + (D.eval z).re := by
    simp_rw [fun w => log_succ (residue P) k w hz]
    have hl := single (h.normal_log hs) hz
    simp only [D, eval_mul, eval_pow, eval_X, eval_C]
    exact (hl.hasSum.add (Complex.reCLM.hasSum
      ((ha.hasSum.div_const _).mul_right _))).tsum_eq
  constructor
  · rintro ⟨J, hJ, j0⟩
    refine ⟨J-D, ⟨by simp [h0,j0], fun z hz => ?_⟩, by simp [h0,j0]⟩
    rw [hJ.2 z hz, eval_sub, Complex.sub_re, shift' z hz]
    ring
  · rintro ⟨J, hJ, j0⟩
    refine ⟨J+D, ⟨by simp [h0,j0], fun z hz => ?_⟩, by simp [h0,j0]⟩
    rw [hJ.2 z hz, eval_add, Complex.add_re, shift' z hz]
    ring

lemma shifts (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ)
    (hk : ρ < k+1) (hn : k ≤ n) :
    Expansion P k ↔ Expansion P n := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    exact ih.trans (h.shift_expansion (h.moment hr hs (hk.trans_le (by gcongr))))

lemma expansion (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) (hk : ρ < k+1) :
    Expansion P k := by
  rcases le_total k 2 with lo|hi
  · exact (h.shifts hr hs hk lo).mpr h.expansion_two
  · exact (h.shifts (by norm_num) h.slope_two (by norm_num) hi).mp h.expansion_two

lemma uniqueness (hJ : IsProduct (regular P) (residue P) k J)
    (hK : IsProduct (regular P) (residue P) k K) : J = K := by
  let f z := (J-K).eval z
  have hd : Differentiable ℂ f := (J-K).differentiable
  have re z : (f z).re = 0 := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (show Tendsto (fun w => (f w).re) (𝓝[≠] z) _ from
        ((Complex.continuous_re.tendsto _).comp (hd z).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds)
      tendsto_const_nhds ?_
    filter_upwards [(h.atomic.at_point z).eventually_residue] with w hw
    simp only [f, eval_sub, Complex.sub_re]
    linarith [hJ.2 w hw, hK.2 w hw]
  have zero : f 0 = 0 := Complex.ext (re 0) (by simp [f,hJ.1,hK.1])
  have hd0 z : deriv f z = 0 := by
    rw [← twPartial_eq_deriv (hd z).hasDerivAt, funext re, twPartial_const]
  exact sub_eq_zero.mp (Polynomial.funext fun z =>
    (is_const_of_deriv_eq_zero hd hd0 z 0).trans (zero.trans (eval_zero ..).symm))

omit h

structure Calm (P : ℂ → ℝ) : Prop where
  zero {z : ℂ} : 1/2 < z.re → residue P z = 0
  decay : Tendsto (fun x : ℝ => Q P x) atTop (𝓝 0)

private lemma degree_le_of_limit
    (ht : Tendsto (fun x : ℝ => (derivative J).eval (x:ℂ) / (x:ℂ)^k) atTop (𝓝 0)) :
    J.natDegree ≤ k := by
  by_contra! hlt
  have hn : derivative J ≠ 0 := mt derivative_eq_zero.mp (by omega)
  have hd : (X^k : ℂ[X]).degree ≤ (derivative J).degree := by
    rw [degree_X_pow, degree_eq_natDegree hn, natDegree_derivative]
    exact_mod_cast (show k ≤ J.natDegree - 1 by omega)
  have ht' : Tendsto Complex.ofReal atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    simpa using tendsto_abs_atTop_atTop (G := ℝ)
  have hb : (fun x : ℝ => (x:ℂ)^k) =O[atTop] fun x : ℝ => (derivative J).eval (x:ℂ) := by
    simpa [Function.comp_def] using (isBigO_cobounded_of_degree_le hd).comp_tendsto ht'
  have ev : ∀ᶠ x : ℝ in atTop, (x:ℂ)^k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact pow_ne_zero _ (by exact_mod_cast hx.ne')
  have hl := hb.trans_isLittleO (isLittleO_of_tendsto' (ev.mono fun _ hx hz => (hx hz).elim) ht)
  obtain ⟨x,hx⟩ := (hl.eventuallyLT_norm_of_eventually_pos
    (ev.mono fun _ => norm_pos_iff.mpr)).exists
  exact lt_irrefl _ hx

lemma Calm.dist_sq (g : Calm P) (hw : residue P w ≠ 0) {x : ℝ} (hx : 0 ≤ x) :
    x^2 + ‖w‖^2 - x ≤ ‖(x:ℂ)-w‖^2 := by
  have hr : w.re ≤ 1/2 := le_of_not_gt (mt g.zero hw)
  rw [← Complex.normSq_eq_norm_sq ((x:ℂ)-w), Complex.normSq_sub, Complex.normSq_ofReal,
    Complex.re_ofReal_mul, Complex.conj_re, Complex.normSq_eq_norm_sq]
  nlinarith

lemma Calm.dist_ge (g : Calm P) (hw : residue P w ≠ 0) {x : ℝ} (hx : 1 ≤ x) :
    ‖w‖ ≤ ‖(x:ℂ)-w‖ := by
  nlinarith [g.dist_sq hw (zero_le_one.trans hx), norm_nonneg ((x:ℂ)-w)]

private lemma tendsto_inv_sub (w : ℂ) :
    Tendsto (fun x : ℝ => ((x:ℂ)-w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_inv]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono ?_
    (tendsto_atTop_add_const_right _ (-w.re) tendsto_id))
  intro x
  simpa [sub_eq_add_neg] using Complex.re_le_norm ((x:ℂ)-w)

private lemma d_div (hz : z ≠ 0) (hw : w ≠ 0) :
    dTerm (residue P) k w z / z^k =
      residue P w / w^k * (z-w)⁻¹ := by
  rw [d_eq hw]
  field_simp

private lemma tendsto_d_div (g : Calm P) (hs : Summable (invWeight P (k+1))) :
    Tendsto (fun x : ℝ => (∑' w, dTerm (residue P) k w x) / (x:ℂ)^k) atTop (𝓝 0) := by
  simp_rw [← tsum_div_const]
  rw [← tsum_zero (α := ℂ) (β := ℂ)]
  refine tendsto_tsum_of_dominated_convergence hs (fun w => ?_) ?_
  · by_cases hw : w = 0
    · subst w; simp [d_zero]
    have ht := (tendsto_inv_sub w).const_mul ((residue P w : ℂ) / w^k)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (d_div (by exact_mod_cast hx.ne') hw).symm
  · filter_upwards [eventually_ge_atTop 1] with x hx w
    by_cases he : w = 0
    · subst w; simpa [d_zero] using invWeight_nonneg P (k+1) 0
    have px : 0 < x := by linarith
    rw [d_div (by exact_mod_cast px.ne') he, invWeight_nat, norm_mul, norm_div,
      norm_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs]
    by_cases hw : residue P w = 0
    · simp [hw]
    rw [pow_succ, ← div_div, ← div_eq_mul_inv]
    gcongr
    exact g.dist_ge hw hx

include h

lemma degree (g : Calm P) (hs : Summable (invWeight P (k+1)))
    (hJ : IsProduct (regular P) (residue P) k J) :
    J.natDegree ≤ k := by
  apply degree_le_of_limit
  have hi : Tendsto (fun x : ℝ => (x:ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_sub 0
  have ht := ((g.decay.sub (hi.const_mul (residue P 0 : ℂ))).mul (hi.pow k)).sub
    (tendsto_d_div g hs)
  simp only [mul_zero, sub_zero, zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1/2)] with x hx
  have hz : residue P x = 0 := g.zero hx
  rw [h.product_d hs hJ hz]
  ring

lemma factorizes (g : Calm P) (hr : 0 ≤ ρ) (hs : Sloped (residue P) ρ) (hk : ρ < k+1) :
    Factorizes (regular P) (residue P) (Q P) k := by
  have hm := h.moment hr hs hk
  obtain ⟨J,hJ,e⟩ := h.expansion hr hs hk
  exact ⟨h.normal_log hm, h.normal_d hm, J, hJ, h.degree g hm hJ, e,
    fun _ hK => h.uniqueness hK hJ, fun _ => h.product_d hm hJ⟩

end FiniteGrowth
end BSD.P5.Behavior

end
end OAI.NumberTheory.BirchSwinnertonDyer

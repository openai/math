module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Page.Gamma
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.TaylorMellin

/-!
# Logarithmic coefficients
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open Complex Filter Set Topology
open scoped ComplexOrder
open BSDSpec.Taylor Page

variable (E : EC ℚ)

def tile (t : Half) (z : ℂ) := 1 + z^2 / ((t:ℝ):ℂ)^2

variable [HalfPlane]

theorem page_H_pos (a : ℝ) : 0 < E.page.H a := by
  have h := mul_pos (E.page_ratio_positive a) E.page_lead_positive
  rwa [div_mul_cancel₀ _ E.page_lead_positive.ne'] at h

/-- Expand log of product with any analytic input real at the center. -/
theorem tile_sum (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hr : ∃ x : ℝ, f 0 = x) (n : ℕ) :
    HasSum (fun t : Half => E.page.m t * lc (tile t ∘ f) n)
      (lc (E.page.H ∘ f) n - lc (fun _ => E.page.B) n) := by
  obtain ⟨x,hx⟩ := hr
  have ht (t : Half) : UnitG (tile t ∘ f) := by
    constructor
    · simp only [Function.comp_apply, tile, hx]
      exact_mod_cast (show 0 < 1 + x^2 / (t:ℝ)^2 by positivity)
    · unfold tile; fun_prop
  have hb : 0 < (E.page.B:ℂ) := by exact_mod_cast E.page_B_pos
  have hu : UnitG (fun z => E.page.H (f z) / (E.page.B:ℂ)) := by
    constructor
    · rw [hx]
      rw [← E.page_B_lead]
      exact E.page_ratio_positive x
    · exact ((E.page_H_entire _).comp hf).div_const
  have he : lc (E.page.H ∘ f) n =
      lc (fun z => E.page.H (f z) / E.page.B) n + lc (fun _ => E.page.B) n := by
    rw [← lc_mul hu (.const hb)]
    simp [div_mul_cancel₀ _ hb.ne', Function.comp_def]
  rw [he, add_sub_cancel_right]
  obtain ⟨s,hso,hs0,hs⟩ : ∃ s, IsOpen s ∧ 0 ∈ s ∧ DifferentiableOn ℂ f s :=
    ⟨_, isOpen_analyticAt ℂ f, hf, fun _ (hz : AnalyticAt ..) =>
      hz.differentiableAt.differentiableWithinAt⟩
  have hl := lc_limit hso hs0 hu
    (E.hBlock_limit.comp f (mapsTo_univ ..) hs.continuousOn)
    (Eventually.of_forall fun t => (E.diff_hBlock t).comp_differentiableOn hs) n
  refine hl.congr fun S => ?_
  change lc (fun z => ∏ t ∈ S, ((tile t ∘ f) z)^E.page.m t) n = _
  rw [lc_prod _ _ (fun t => (ht t).pow _)]
  exact Finset.sum_congr rfl fun t _ => lc_pow (ht t) _ n

private theorem sum_c (n : ℕ) (hn : 1 < n) :
    HasSum (fun t : Half => E.page.m t * lc (tile t) n)
      ((-1)^n/n * tail 0 n + E.page.c n) := by
  have hu : UnitG E.page.u :=
    ⟨by rw [E.page_u_zero]; exact E.page_lead_positive, E.page_differentiable_u.analyticAt _⟩
  have hf : UnitG E.page.factor := by
    simpa using unit_factor E.page_A_pos 0 (-1)
  have he : lc E.page.H n = (-1)^n/n * tail 0 n + E.page.c n := by
    change _ = _ + lc E.page.u n
    rw [← lc_factor E.page_A_pos n hn, ← lc_mul hf hu]
    apply congrFun (lc_congr _) n
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds
      (show -1 < (0:ℂ).re by norm_num))] with z hz
    exact (factor_u E.page_A_pos z (by linarith)).symm
  simpa [he, lc_const, show n ≠ 0 by omega] using E.tile_sum id analyticAt_id ⟨0,by simp⟩ n

omit [HalfPlane] in
private theorem lc_tile (t : Half) (n : ℕ) (hn : 0 < n) :
    lc (tile t) n = -(I / (t:ℝ))^n / n - (-(I / (t:ℝ)))^n / n := by
  rw [show tile t = fun z => (1 - I / (t:ℝ) * z) * (1 - -(I / (t:ℝ)) * z) by
        ext z; unfold tile; ring_nf; simp [I_sq],
    lc_mul (.affine one_pos _) (.affine one_pos _),
    lc_affine one_pos _ n hn, lc_affine one_pos _ n hn]
  simp only [div_one]; ring

theorem page_odd (n : ℕ) (hn : 0 < n) :
    E.page.c (2*n+1) = (tail 0 (2*n+1) / (2*n+1) : ℝ) := by
  have hs := E.sum_c (2*n+1) (by omega)
  have h0 : HasSum (fun t : Half => E.page.m t * lc (tile t) (2*n+1)) 0 := by
    refine hasSum_zero.congr_fun fun t => ?_
    rw [lc_tile t _ (by omega), (odd_two_mul_add_one n).neg_pow]
    simp
  have h := hs.unique h0
  rw [(odd_two_mul_add_one n).neg_one_pow] at h
  push_cast at h ⊢
  linear_combination h

theorem page_even_moment (n : ℕ) (hn : 0 < n) :
    ∃ S : ℝ, HasSum (fun t : Half => E.page.m t / (t : ℝ)^(2*n)) S ∧
      E.page.c (2*n) = (-tail 0 (2*n) / (2*n) + (-1)^(n-1)*S/n : ℝ) := by
  let f (t : Half) := E.page.m t / (t:ℝ)^(2*n)
  let c := (-1:ℂ)^(n-1)/n
  have hc : c ≠ 0 := div_ne_zero (by simp) (by exact_mod_cast hn.ne')
  have ht (t : Half) : E.page.m t * lc (tile t) (2*n) = c * f t := by
    rw [lc_tile t _ (by omega), (even_two_mul n).neg_pow, div_pow,
      pow_mul I, I_sq]
    have he : (-1:ℂ)^n = - (-1)^(n-1) := by
      conv_lhs => rw [show n = n-1+1 by omega, pow_succ]
      ring
    rw [he]
    unfold c f; push_cast; ring
  have hs := E.sum_c (2*n) (by omega)
  simp only [ht, (even_two_mul n).neg_one_pow] at hs
  have hf : Summable f := by
    apply summable_ofReal.mp
    exact (hs.summable.div_const c).congr fun t => mul_div_cancel_left₀ _ hc
  refine ⟨_, hf.hasSum, ?_⟩
  have h := hs.unique ((hasSum_ofReal.mpr hf.hasSum).mul_left c)
  unfold c at h
  push_cast at h ⊢
  linear_combination h

omit [HalfPlane] in
theorem pos_real {z : ℂ} (h : 0 < z) : ∃ b : ℝ, 0 < b ∧ z = b :=
  ⟨_, h.1, Complex.ext rfl h.2.symm⟩

theorem page_series : E.page.Series where
  real := by rw [page_u_zero, page_B_lead]
  leading_pos := E.page_B_pos
  H_zero := by rw [page_H_zero, page_B_lead]
  entire := by rw [page_L]; exact E.entireL_differentiable
  rank := by rw [page_L, page_r, analyticOrderAt_one]
  rootNumber := E.page_rootNumber
  leading := by rw [page_L, page_r]; exact E.page_B_lead
  following := E.page_next
  multiplicity := E.page_multiplicity
  line _ := E.page_line
  infinite := E.page_infinite
  least := E.page_first
  summable := E.page_summable
  product := E.page_product
  positive n := pos_real (E.page_H_positive n)
  radius_inv := E.page_radii.1
  radius_log := E.page_radii.2
  odd := E.page_odd
  even := E.page_even_moment
  upper := by
    rw [page_B, page_r, page_A]
    exact (re_le_norm _).trans_lt E.norm_leadingCoeff_bound
  upper_additive := by
    rw [page_B, page_N, page_A]
    exact fun h => (re_le_norm _).trans_lt (E.norm_leadingCoeff_additive h)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Cap

/-!
# The split Mellin transform

For the analytic upper bounds for E and its twists; applicable to
any elliptic curve over ℚ.

Let A = √N/(2π). Use G(z) = A^z Γ(1+z) L(1+z),
entire after cancellation at gamma poles.
This is the Mellin transform, normalized for u ↔ 1/u symmetry.
We split at u=1.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Split

open Common Modular Complex Filter Topology Set MeasureTheory
open scoped Real

variable (E : EC ℚ)

noncomputable abbrev root := √(E.conductor)

def A := root E / (2 * π)

def q (u : ℝ) := Real.exp (-u / A E)

def f (u : ℝ) := plumb E.form ((root E)⁻¹ * u)

def G (z : ℂ) := mellin (f E) (1 + z) / A E

theorem rp : 0 < root E :=
  Real.sqrt_pos.mpr (by exact_mod_cast E.conductor_pos)

theorem Apos : 0 < A E := div_pos (rp E) (by positivity)

theorem qpos (u : ℝ) : 0 < q E u := Real.exp_pos _

theorem q_eq (u : ℝ) : q E u = Real.exp (-(A E)⁻¹ * u) := by
  unfold q
  rw [neg_div, div_eq_inv_mul, neg_mul]

theorem conv (s : ℂ) : MellinConvergent (f E) s :=
  (MellinConvergent.comp_mul_left (inv_pos.mpr (rp E))).mpr (E.conv_xi _)

theorem invert {u : ℝ} (hu : 0 < u) :
    f E u⁻¹ = E.rootNumber * (u : ℂ)^2 * f E u := by
  have sq : (E.conductor : ℝ) = root E ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have := rp E
  unfold f
  rw [show (root E)⁻¹ * u⁻¹ = (E.conductor * ((root E)⁻¹ * u))⁻¹ by rw [sq]; field_simp,
      E.fricke_plumb (by positivity)]
  rw [show (E.conductor : ℂ) = (root E : ℂ)^2 by exact_mod_cast sq]
  push_cast
  have : (root E : ℂ) ≠ 0 := ofReal_ne_zero.mpr (rp E).ne'
  field_simp

def J (z : ℂ) := ∫ u : ℝ in Ioi 1, (u:ℂ)^z * f E u

theorem conv' (z : ℂ) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^z * f E u) (Ioi 0) := by
  simpa [MellinConvergent] using conv E (1+z)

private def lower := (Iio (1:ℝ)).indicator (f E)

theorem G_split (z : ℂ) :
    G E z = (J E z + E.rootNumber * J E (-z)) / A E := by
  have he : mellin (lower E) (1+z) = E.rootNumber * J E (-z) := by
    rw [← neg_neg (1+z), ← mellin_comp_inv, mellin, J, ← integral_const_mul]
    rw [← show Ioi (0:ℝ) ∩ Ioi 1 = Ioi 1 by simp, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have hn := ofReal_ne_zero.mpr hu.ne'
    have hm : u⁻¹ ∈ Iio (1:ℝ) ↔ u ∈ Ioi (1:ℝ) := inv_lt_one₀ hu
    simp only [smul_eq_mul, lower, indicator, hm]
    split
    · rw [invert E hu, show - (1 + z) - 1 = -z + -2 by ring, cpow_add _ _ hn,
        cpow_neg (y:=2), cpow_ofNat]
      field_simp
    · simp
  rw [G, ← he, mellin, mellin, lower, J]
  simp_rw [add_sub_cancel_left, ← indicator_smul]
  rw [setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, ← integral_Ioc_eq_integral_Ioo]
  simp only [smul_eq_mul]
  rw [add_comm, ← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union _ measurableSet_Ioi
    ((conv' E z).mono_set Ioc_subset_Ioi_self)
    ((conv' E z).mono_set (Ioi_subset_Ioi zero_le_one))]
  exact disjoint_left.mpr fun _ h h' => h.2.not_gt h'

theorem G_flip (z : ℂ) : G E (-z) = E.rootNumber * G E z := by
  rw [G_split, G_split, neg_neg]
  rcases E.rootNumber_eq with h | h <;> rw [h] <;> push_cast <;> ring

theorem G_xi (z : ℂ) :
    G E z = ((root E : ℂ)^(1+z) * E.xi (1+z)) / A E := by
  have he := mellin_comp_mul_left (f E) (1+z) (rp E)
  simp only [f, inv_mul_cancel_left₀ (rp E).ne', smul_eq_mul, cpow_neg] at he
  have hp : (root E : ℂ)^(1+z) ≠ 0 := cpow_ne_zero_iff.mpr
    (Or.inl (ofReal_ne_zero.mpr (rp E).ne'))
  rw [G, EC.xi, he, mul_inv_cancel_left₀ hp]

theorem diff_G : Differentiable ℂ (G E) := by
  rw [funext (G_xi E)]
  exact (((differentiable_id.const_add 1).const_cpow
    (Or.inl (ofReal_ne_zero.mpr (rp E).ne'))).mul
    (E.differentiable_xi.comp (differentiable_id.const_add 1))).div_const _

def factor (z : ℂ) := (A E : ℂ)^z * Gamma (1+z)

theorem G_eq {z : ℂ} (hz : 0 < (1+z).re) :
    G E z = factor E z * E.entireL (1+z) := by
  have ea : root E = A E * (2 * π) := (div_mul_cancel₀ _ (by positivity)).symm
  have ha : (A E : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Apos E).ne'
  have hg := Gamma_ne_zero_of_re_pos hz
  rw [factor, G_xi, ea, ofReal_mul, mul_cpow_ofReal_nonneg (Apos E).le (by positivity),
    cpow_add _ _ ha, cpow_one, E.entireL_eq_xi, ofReal_mul, ofReal_ofNat]
  field_simp

theorem factor_zero : factor E 0 = 1 := by simp [factor]

private theorem around : ∀ᶠ z : ℂ in 𝓝 0, 0 < (1+z).re :=
  (show ContinuousAt (fun z : ℂ => (1+z).re) 0 by fun_prop).eventually
    (lt_mem_nhds (show 0 < (1+(0:ℂ)).re by simp))

theorem factor_analytic : AnalyticAt ℂ (factor E) 0 := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [around] with z hz
  have hg := differentiableAt_Gamma (1+z) (fun m h => by
    rw [h, neg_re, natCast_re] at hz
    exact (neg_nonpos.mpr (Nat.cast_nonneg m)).not_gt hz)
  exact (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr (Apos E).ne')) _).mul
    (hg.comp z (differentiableAt_id.const_add _))

theorem G_eventually : G E =ᶠ[𝓝 0] fun z => factor E z * E.entireL (1+z) :=
  around.mono fun _ => G_eq E

def F (u : ℝ) : ℂ := ∑' n : ℕ, (E.an n : ℂ) / n * (q E u : ℂ)^n

private theorem plumb_series {g} {b} (h : QSeries 1 g b) {u : ℝ} (hu : 0 < u) :
    HasSum (fun n => b n * (q E u : ℂ)^n) (plumb g ((root E)⁻¹ * u)) := by
  have hi : 0 < (I * ↑((root E)⁻¹ * u)).im := by
    rw [I_mul_im, ofReal_re]
    exact mul_pos (inv_pos.mpr (rp E)) hu
  rw [plumb, UpperHalfPlane.ofComplex_apply_of_im_pos hi]
  have he : Function.Periodic.qParam 1 (I * ↑((root E)⁻¹ * u)) = q E u := by
    rw [Function.Periodic.qParam, q, A, ofReal_exp]
    push_cast
    rw [div_one, div_div_eq_mul_div]
    congr 1
    linear_combination 2 * π * (root E : ℂ)⁻¹ * u * I_sq
  exact (h _).congr_fun fun n => by rw [← he]

theorem series_f {u : ℝ} (hu : 0 < u) :
    HasSum (fun n => (E.an n : ℂ) * (q E u : ℂ)^n) (f E u) :=
  plumb_series E E.qSeries_form hu

theorem series_F {u : ℝ} (hu : 0 < u) :
    HasSum (fun n => (E.an n : ℂ) / n * (q E u : ℂ)^n) (F E u) := by
  obtain ⟨_,_,h⟩ := E.qSeries_form.primitive_one E.cusp_form
  exact (plumb_series E h hu).summable.hasSum

theorem deriv_F {u : ℝ} (hu : 0 < u) :
    HasDerivAt (F E) (-(f E u / A E)) u := by
  obtain ⟨g,hg,h⟩ := E.qSeries_form.primitive_one E.cusp_form
  have he : F E =ᶠ[𝓝 u] fun y => plumb g ((root E)⁻¹ * y) :=
    (eventually_gt_nhds hu).mono fun y hy => (plumb_series E h hy).tsum_eq
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert! (hg.deriv_plumb (mul_pos (inv_pos.mpr (rp E)) hu)).scomp u
    ((hasDerivAt_id' u).const_mul (root E)⁻¹) using 1
  rw [A, f, real_smul, mul_one, ofReal_inv, ofReal_div, ofReal_mul, ofReal_ofNat,
    div_div_eq_mul_div]
  ring

/-- Decay bounds, with exponent of the first q term. -/
private theorem decay {p : ℝ → ℂ} {b : ℕ → ℂ} (h0 : b 0 = 0)
    (hs : ∀ u, 0 < u → HasSum (fun n => b n * (q E u : ℂ)^n) (p u)) :
    ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ‖p u‖ ≤ C * q E u := by
  let K (n) := ‖b n * (q E 1 : ℂ)^n‖
  have hK : Summable K := (hs 1 zero_lt_one).summable.norm
  refine ⟨(∑' n, K n) / q E 1, fun u hu => ?_⟩
  have hle : q E u ≤ q E 1 :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hu) (Apos E).le)
  have hs' := hs u (zero_lt_one.trans_le hu)
  rw [← hs'.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs'.summable.norm).trans (hasSum_le ?_
    hs'.summable.norm.hasSum ((hK.hasSum.div_const _).mul_right _))
  intro n
  unfold K
  rw [norm_mul, norm_mul, norm_pow, norm_pow,
    norm_real, Real.norm_of_nonneg (qpos E u).le,
    norm_real, Real.norm_of_nonneg (qpos E 1).le]
  cases n with
  | zero => simp [h0]
  | succ n =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, mul_div_cancel_right₀ _ (qpos E 1).ne']
    have := qpos E u
    gcongr

theorem decay_f : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ‖f E u‖ ≤ C * q E u :=
  decay E (by simp) (fun _ => series_f E)

theorem decay_F : ∃ C : ℝ, ∀ u : ℝ, 1 ≤ u → ‖F E u‖ ≤ C * q E u :=
  decay E (by simp) (fun _ => series_F E)

/-! Integration by parts on u ≥ 1. -/

def K (z : ℂ) := ∫ u : ℝ in Ioi 1, (u:ℂ)^(z-1) * F E u

open Asymptotics

theorem conv_K (z : ℂ) :
    IntegrableOn (fun u : ℝ => (u:ℂ)^(z-1) * F E u) (Ioi 1) ∧ DifferentiableAt ℂ (K E) z := by
  let v := (Ioi (1:ℝ)).indicator (F E)
  have eq : K E = mellin v := by
    funext s
    simp_rw [K, mellin, v, ← indicator_smul]
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right zero_le_one]
    rfl
  have hc : LocallyIntegrableOn v (Ioi 0) volume := by
    have : ContinuousOn (F E) (Ioi 0) :=
      fun _ hu => (deriv_F E hu).continuousAt.continuousWithinAt
    intro u hu
    obtain ⟨s,hs,hi⟩ := this.locallyIntegrableOn measurableSet_Ioi (μ:=volume) u hu
    exact ⟨s,hs,hi.indicator measurableSet_Ioi⟩
  have ht : v =O[atTop] fun u => Real.exp (-(A E)⁻¹ * u) := by
    obtain ⟨c,hc⟩ := decay_F E
    refine isBigO_iff.mpr ⟨c, ?_⟩
    filter_upwards [eventually_gt_atTop (1:ℝ)] with u hu
    rw [show v u = F E u from indicator_of_mem hu _, Real.norm_of_nonneg
      (Real.exp_pos _).le, ← q_eq]
    exact hc u hu.le
  obtain ⟨b,hb⟩ := exists_lt z.re
  have hv : v =O[𝓝[>] 0] fun u => u ^ (-b) := by
    refine isBigO_iff.mpr ⟨0, ?_⟩
    filter_upwards [(eventually_lt_nhds (show (0:ℝ)<1 by simp)).filter_mono
      nhdsWithin_le_nhds] with u hu
    simp [v, hu.not_gt]
  have hp := inv_pos.mpr (Apos E)
  rw [eq]
  refine ⟨?_, mellin_differentiableAt_of_isBigO_rpow_exp hp hc ht hv hb⟩
  have m := mellinConvergent_of_isBigO_rpow_exp hp hc ht hv hb
  simp_rw [MellinConvergent, v, ← indicator_smul] at m
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left zero_le_one] at m
  exact m

private theorem boundary (z : ℂ) : Tendsto (fun u : ℝ => (u:ℂ)^z * F E u) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := decay_F E
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero z.re _ (inv_pos.mpr (Apos E))).const_mul c
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  have hp := zero_lt_one.trans_le hu
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp, mul_left_comm c, ← q_eq]
  exact mul_le_mul_of_nonneg_left (hc u hu) (Real.rpow_nonneg hp.le _)

private theorem ibp (z : ℂ) :
    J E z / A E = F E 1 + z * K E z := by
  have hd (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun y : ℝ => (y:ℂ)^z * F E y)
        (z * ((u:ℂ)^(z-1) * F E u) - (u:ℂ)^z * f E u / A E) u := by
    have hx : HasDerivAt (fun y : ℝ => (y:ℂ)^z) (z * (u:ℂ)^(z-1)) u := by
      rcases eq_or_ne z 0 with rfl|hz
      · simpa using hasDerivAt_const u (1:ℂ)
      exact hasDerivAt_ofReal_cpow_const hu.ne' hz
    rw [sub_eq_add_neg, ← mul_assoc, mul_div_assoc, ← mul_neg]
    exact hx.mul (deriv_F E hu)
  have hl := (conv_K E z).1.const_mul z
  have hr := ((conv' E z).mono_set (Ioi_subset_Ioi zero_le_one)).div_const (A E : ℂ)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto
    (hd 1 zero_lt_one).continuousAt.continuousWithinAt
    (f':=fun u : ℝ => z * ((u:ℂ)^(z-1) * F E u) - (u:ℂ)^z * f E u / A E)
    (fun u hu => hd u (zero_lt_one.trans hu)) (hl.sub hr) (boundary E z)
  rw [ofReal_one, one_cpow, one_mul, integral_sub hl hr, integral_const_mul, integral_div] at e
  unfold J K
  linear_combination -e

theorem G_ibp (z : ℂ) :
    G E z = (1 + E.rootNumber) * F E 1 + z * (K E z - E.rootNumber * K E (-z)) := by
  rw [G_split, add_div, mul_div_assoc, ibp, ibp]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Split

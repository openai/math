module
public import OAI.NumberTheory.BSD.C09.Wave.AsProfile
public import OAI.NumberTheory.BSD.C07.Haar.Pin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public section
noncomputable section

open Set MeasureTheory
open scoped Quaternion RealInnerProductSpace

namespace OAI.NumberTheory.BSD

variable {G : PhaseGroup}

namespace PhaseGroup.Standard

theorem integral_coe (hG : G.Standard) : ∫ g : G, (g : ℍ) ∂G.haar = 0 := by
  let c : G := ⟨-1, torus_le_of_standard hG neg_one_mem_torus⟩
  have h := integral_mul_left_eq_self (μ := G.haar) (fun g : G => (g : ℍ)) c
  have h' : ∀ g : G, ((c * g : G) : ℍ) = -(g : ℍ) := fun g => neg_one_mul _
  simp only [h', integral_neg] at h
  apply (smul_eq_zero.mp (show (2:ℝ) • _ = (0 : ℍ) from ?_)).resolve_left (by norm_num)
  rw [two_smul]
  exact neg_eq_iff_add_eq_zero.mp h

theorem integral_inner_smul_coe (hG : G.Standard) (q : ℍ) :
    (4 : ℝ) • (∫ g : G, ⟪(g : ℍ), q⟫ • (g : ℍ) ∂G.haar) = q := by
  let u (i : Fin 4) : G := ⟨qbU i, hG.qb_mem i⟩
  let f (g : G) := ⟪(g : ℍ), q⟫ • (g : ℍ)
  have hsum (g : G) : ∑ i, f (u i * g) = q := by
    change ∑ i, ⟪qb i * g, q⟫ • (qb i * g) = q
    simp_rw [qinner_mul_right, ← smul_mul_assoc]
    rw [← Finset.sum_mul, qb.sum_repr', ← UQuat.inv_eq_star,
      inv_mul_cancel_right₀ (UQuat.coe_ne_zero _)]
  have hi (i : Fin 4) : Integrable (fun g => f (u i * g)) G.haar :=
    Continuous.integrable_of_hasCompactSupport (by unfold f; fun_prop) (.of_compactSpace _)
  have h := integral_finsetSum Finset.univ (fun i _ => hi i)
  simp only [hsum, integral_const, probReal_univ, one_smul,
    integral_mul_left_eq_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using h.symm

end PhaseGroup.Standard

private theorem integral_inner_aux {f : G → ℍ} (hf : Continuous f) (q : ℍ) :
    (∫ g : G, ⟪f g, q⟫ ∂G.haar) = ⟪∫ g, f g ∂G.haar, q⟫ := by
  simp_rw [real_inner_comm q]
  exact (innerSL ℝ q).integral_comp_comm
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem PhaseGroup.Standard.integral_inner (hG : G.Standard) (q : ℍ) :
    ∫ g : G, ⟪(g : ℍ), q⟫ ∂G.haar = 0 := by
  rw [integral_inner_aux (by fun_prop), hG.integral_coe, inner_zero_left]

theorem PhaseGroup.Standard.integral_inner_mul_inner (hG : G.Standard) (q r : ℍ) :
    ∫ g : G, ⟪(g : ℍ), q⟫ * ⟪(g : ℍ), r⟫ ∂G.haar = ⟪q, r⟫ / 4 := by
  conv_lhs =>
    arg 2
    ext
    rw [← real_inner_smul_left]
  rw [integral_inner_aux (by fun_prop), eq_div_iff (by norm_num : (4:ℝ) ≠ 0),
    mul_comm, ← real_inner_smul_left, hG.integral_inner_smul_coe]

namespace WaveSum

theorem integral_harm (hG : G.Standard) (q : ℍ) :
    ∫ g : G, harm q g ∂G.haar = 8 * ‖q‖ := by
  unfold harm
  rw [integral_add (integrable_const _), integral_const, integral_const_mul,
    hG.integral_inner, mul_zero, add_zero, probReal_univ, one_smul]
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem integral_harm_smul (hG : G.Standard) (q : ℍ) :
    ∫ g : G, harm q g • (g : ℍ) ∂G.haar = q := by
  unfold harm
  simp only [add_smul, mul_smul (4:ℝ)]
  rw [integral_add, integral_smul, hG.integral_coe, smul_zero, zero_add,
    integral_smul, hG.integral_inner_smul_coe]
  all_goals exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

theorem integral_harm_mul_harm (hG : G.Standard) (q r : ℍ) :
    ∫ g : G, harm q g * harm r g ∂G.haar =
      (8 * ‖q‖) * (8 * ‖r‖) + 4 * ⟪q, r⟫ := by
  conv_lhs =>
    arg 2
    ext
    arg 2
    rw [harm]
  conv_lhs =>
    arg 2
    ext
    rw [mul_add, mul_left_comm _ (4:ℝ), ← real_inner_smul_left]
  rw [integral_add, integral_mul_const, integral_harm hG, integral_const_mul,
    integral_inner_aux (by fun_prop), integral_harm_smul hG]
  all_goals exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)

open Real

private theorem integral_exp_neg_half {a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioo a b, exp (-t/2)) = 2 * (exp (-a/2) - exp (-b/2)) := by
  have hd (t : ℝ) :
      HasDerivAt (fun x => -2 * exp (-x/2)) (exp (-t/2)) t := by
    convert (((hasDerivAt_id' t).neg.div_const 2).exp.const_mul (-2)) using 1
    all_goals first | rfl | (simp only [Pi.neg_apply]; ring)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) ..)]
  ring

theorem integral_strip (hG : G.Standard) (q : ℍ) (a b t : ℝ) :
    (∫ g, strip G q a b (Z.mk t g) ∂G.haar) =
      if t ∈ Ioo a b then 8 * ‖q‖ / exp (t/2) else 0 := by
  by_cases h : t ∈ Ioo a b
  · simp only [strip_apply, Z.t_mk, Z.g_mk, Z.rho_mk, h, ↓reduceIte]
    rw [integral_div, integral_harm hG]
  · simp [strip_apply, h]

theorem mass_strip (hG : G.Standard) (q : ℍ) {a b : ℝ} (hab : a ≤ b) :
    (strip G q a b).mass = 8 * ‖q‖ * (2 * (exp (-a/2) - exp (-b/2))) := by
  rw [Profile.mass, Z.integral_κ (Profile.integrable _),
    ← integral_exp_neg_half hab, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  rw [integral_strip hG]
  by_cases h : t ∈ Ioo a b
  · rw [ite_eq_left h, indicator_of_mem h, neg_div, exp_neg, div_eq_mul_inv]
  · rw [ite_eq_right h, indicator_of_notMem h]

theorem amp_strip (hG : G.Standard) (q : ℍ) (a b : ℝ) :
    (strip G q a b).amp = max (b-a) 0 * (8 * ‖q‖) := by
  rw [Profile.amp, Z.integral_κ (Profile.integrable_rho _),
    ← Real.volume_real_Ioo, ← smul_eq_mul, ← setIntegral_const,
    ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  simp only [Z.rho_mk]
  rw [integral_const_mul, integral_strip hG]
  by_cases h : t ∈ Ioo a b
  · rw [ite_eq_left h, indicator_of_mem h, mul_div_cancel₀ _ (exp_ne_zero _)]
  · rw [ite_eq_right h, indicator_of_notMem h, mul_zero]

set_option backward.isDefEq.respectTransparency false in
theorem mixed_strip (hG : G.Standard) (q : ℍ) (a b : ℝ) :
    (strip G q a b).mixed = max (b-a) 0 • q := by
  rw [Profile.mixed, Z.integral_κ (Profile.integrable_mark _),
    ← Real.volume_real_Ioo, ← setIntegral_const, ← integral_indicator measurableSet_Ioo]
  congr 1
  funext t
  by_cases h : t ∈ Ioo a b
  · simp only [strip_apply, Z.mark, Z.t_mk, Z.g_mk, Z.rho_mk,
      ite_eq_left h, indicator_of_mem h, smul_smul, div_mul_cancel₀ _ (exp_ne_zero _)]
    exact integral_harm_smul hG q
  · simp [strip_apply, h]

variable (P : WaveSum)

theorem mass_profile (hG : G.Standard) :
    (P.profile G).mass = P.mass := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl _ =>
    have h : 0 < b-a := zero_lt_one.trans hl
    rw [profile_single _ _ hl, mass_strip hG _ (sub_nonneg.mp h.le), mass_single _ hl,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
    ring

theorem comass_profile (hG : G.Standard) :
    (P.profile G).comass = P.comass := by
  rw [← Profile.mass_star, ← profile_star, mass_profile _ hG, mass_star]

theorem amp_profile (hG : G.Standard) :
    (P.profile G).amp = P.amp := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl _ =>
    have h : 0 < b-a := zero_lt_one.trans hl
    rw [profile_single _ _ hl, amp_strip hG, amp_single _ hl, max_eq_left h.le,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le), mul_left_comm,
      mul_inv_cancel_left₀ h.ne']

theorem mixed_profile (hG : G.Standard) :
    (P.profile G).mixed = P.q := by
  induction P with
  | zero => simp
  | add => simp [*]
  | single q a b hl _ =>
    have h : 0 < b-a := zero_lt_one.trans hl
    rw [profile_single _ _ hl, mixed_strip hG, q_single _ hl, max_eq_left h.le,
      smul_smul, mul_inv_cancel₀ h.ne', one_smul]

end WaveSum
end OAI.NumberTheory.BSD

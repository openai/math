module

public import OAI.NumberTheory.BSD.C02.Courier.Forms
public import OAI.NumberTheory.RankCircuits.GWidth

import OAI.NumberTheory.RankCircuits.DeskTheory.Gaussian
import OAI.NumberTheory.RankCircuits.Momentum.Homogeneous
import OAI.NumberTheory.RankCircuits.Momentum.Absolute
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace OAI.NumberTheory.BSD.C02.Shell

noncomputable section

open RankCircuits
open MeasureTheory ProbabilityTheory Momentum Filter
open scoped RealInnerProductSpace ENNReal

variable {p : Nat.Primes} {S : Set Plane}

private theorem pgt (p : Nat.Primes) : 1 < (p.val : ℝ) := by
  exact_mod_cast p.property.one_lt

public theorem axis (hS : Shell p S) :
    ∃ (a : ℝ) (_ : 0 < a) (u : Plane) (_ : ‖u‖ = 1),
      ∀ q, q ∈ S ↔ a < |⟪u, q⟫| ∧ |⟪u, q⟫| < p.val * a := by
  have f (q : Plane) : ⟪Scene.up ℝ, q⟫ = q.fst := by
    simp [Scene.up, WithLp.prod_inner_apply]
  have u : ‖Scene.up ℝ‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, f]
    exact Real.sqrt_one
  obtain ⟨a, ha, e, rfl⟩ := hS
  refine ⟨a, ha, e.symm (Scene.up ℝ), (e.symm.norm_map _).trans u, fun q => ?_⟩
  rw [← e.inner_map_map, e.apply_symm_apply, f]
  exact mem_shell

public theorem zero_notMem (hS : Shell p S) : 0 ∉ S := by
  obtain ⟨a, ha, u, hu, h⟩ := hS.axis
  simp [h, ha.not_gt]

public theorem measure_lt_top (hS : Shell p S) : Λ Plane S < ∞ := by
  obtain ⟨a, ha, u, hu, h⟩ := hS.axis
  apply (measure_mono _).trans_lt (Λ_tail_lt_top Plane ha)
  intro q hq
  have b := abs_real_inner_le_norm u q
  rw [hu, one_mul] at b
  exact ((h q).1 hq).1.trans_le b

-- From RankCircuits/Virtual/Dominated.
private lemma wall_null {u : Plane} (hu : u ≠ 0) (b : ℝ) :
    ∀ᵐ q ∂Λ Plane, ⟪u, q⟫ ≠ b := by
  let wall : AffineSubspace ℝ Plane := ⟨{q | ⟪u, q⟫ = b}, by
    intro c x y z hx hy hz
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add] at *
    rw [inner_add_right, inner_smul_right, inner_sub_right, hx, hy, hz]
    ring⟩
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine ac_Λ _ (Measure.addHaar_affineSubspace _ wall ?_)
  intro h
  have he (k : Plane) : ⟪u, k⟫ = b := show k ∈ wall from by rw [h]; trivial
  exact hu (inner_self_eq_zero.mp (by rw [he, ← he 0, inner_zero_right]))

/-- The dilations of S cover almost every q. -/
public lemma ae_exists_scale (hS : Shell p S) :
    ∀ᵐ q ∂Λ Plane, ∃ j : ℤ, ((p.val : ℝ) ^ j) • q ∈ S := by
  have pp : 0 < (p.val : ℝ) := zero_lt_one.trans (pgt p)
  obtain ⟨a, ha, u, hu, h⟩ := hS.axis
  have un : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have w : ∀ᵐ q ∂Λ Plane, ∀ n : ℤ, |⟪u, q⟫| ≠ p.val ^ n * a := by
    rw [ae_all_iff]
    intro n
    let b : ℝ := p.val ^ n * a
    filter_upwards [wall_null un b, wall_null un (-b)] with q q1 q2
    rcases abs_choice ⟪u, q⟫ with e|e
    · exact e.symm ▸ q1
    · rw [e]
      exact fun h => q2 (neg_eq_iff_eq_neg.mp h)
  filter_upwards [w, wall_null un 0] with q nq non
  obtain ⟨n, l, r⟩ := exists_mem_Ico_zpow (div_pos (abs_pos.mpr non) ha) (pgt p)
  rw [le_div_iff₀ ha] at l
  rw [div_lt_iff₀ ha, zpow_add_one₀ pp.ne', mul_assoc] at r
  refine ⟨-n, (h _).2 ?_⟩
  rw [real_inner_smul_right, abs_mul, abs_of_pos (zpow_pos pp _), zpow_neg,
    lt_inv_mul_iff₀ (zpow_pos pp _), inv_mul_lt_iff₀ (zpow_pos pp _)]
  exact ⟨l.lt_of_ne (nq n).symm, r⟩

variable {f : Plane → ℝ}
local notation "c₀" => Real.sqrt (2 * Real.pi)
open Set DeskTheory.Proof

private lemma fiber (hS : Shell p S)
    (hs : ∀ (r : ℝ), 0 < r → ∀ q, f (r • q) = r * f q) :
    ∀ᵐ q ∂stdGaussian Plane,
      IntegrableOn (fun r => S.indicator f (scaleInv r • q)) (Ioi 0) volume ∧
      (∫ r in Ioi 0, S.indicator f (scaleInv r • q)) =
        Real.log p.val * c₀ * f q := by
  have pp : 0 < (p.val : ℝ) := zero_lt_one.trans (pgt p)
  obtain ⟨a, ha, u, hu, h⟩ := hS.axis
  have un : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  filter_upwards [Gaussian.projection_ae un] with q hq
  let b := c₀ * |⟪u, q⟫| / a
  have hb : 0 < b := by unfold b; positivity
  have hop : 0 < b / p.val := div_pos hb pp
  have ord : b / p.val ≤ b := div_le_self hb.le (pgt p).le
  let I := Ioo (b / p.val) b
  have e : (fun r => S.indicator f (scaleInv r • q)) =ᵐ[volume.restrict (Ioi 0)]
      I.indicator (fun r => c₀ * f q * (1 / r)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have m : scaleInv r • q ∈ S ↔ r ∈ I := by
      rw [h, real_inner_smul_right, abs_mul, abs_of_pos (scaleInv_pos hr)]
      unfold I b scaleInv
      rw [and_comm, mem_Ioo]
      apply and_congr <;> field_simp
    by_cases hrI : r ∈ I
    · rw [indicator_of_mem (m.2 hrI), indicator_of_mem hrI, hs _ (scaleInv_pos hr)]
      unfold scaleInv
      ring
    · rw [indicator_of_notMem (mt m.1 hrI), indicator_of_notMem hrI]
  have μ : (volume.restrict (Ioi 0)).restrict I = volume.restrict I := by
    rw [Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left (show I ⊆ Ioi 0 from fun _ hx => hop.trans hx.1)]
  constructor
  · apply Integrable.congr _ e.symm
    rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, μ]
    apply (ContinuousOn.integrableOn_Icc _ (μ := volume)).mono_set Ioo_subset_Icc_self
    exact continuousOn_const.mul (continuousOn_const.div continuousOn_id
      (fun r hr => (hop.trans_le hr.1).ne'))
  · rw [integral_congr_ae e, integral_indicator measurableSet_Ioo, μ,
      integral_const_mul]
    unfold I
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ord, integral_one_div,
      show b / (b / p.val) = (p.val : ℝ) by field_simp]
    · ring
    · rw [uIcc_of_le ord]
      exact fun h => hop.not_ge h.1

public theorem integral (hS : Shell p S)
    (hs : ∀ (r : ℝ), 0 < r → ∀ q, f (r • q) = r * f q)
    (hm : Measurable f) (hi : Integrable f (stdGaussian Plane)) :
    IntegrableOn f S (Λ Plane) ∧
      (∫ q in S, f q ∂Λ Plane) = Real.log p.val * c₀ * ∫ q, f q ∂stdGaussian Plane := by
  let μ := (stdGaussian Plane).prod (volume.restrict (Ioi (0 : ℝ)))
  let θ := fun x : Plane × ℝ => scaleInv x.2 • x.1
  have μeq : (Λ Plane).restrict S = (μ.map θ).restrict S := by
    have e : S ⊆ {(0 : Plane)}ᶜ := subset_compl_singleton_iff.mpr hS.zero_notMem
    rw [Λ, Measure.restrict_restrict hS.measurableSet, inter_eq_self_of_subset_left e]
  have m : Measurable θ := by unfold θ; fun_prop
  have sm := hm.indicator hS.measurableSet
  have fib := fiber hS hs
  have gi : Integrable (fun x => S.indicator f (θ x)) μ := by
    refine (integrable_prod_iff (sm.comp m).aestronglyMeasurable).2 ⟨fib.mono (fun _ h => h.1), ?_⟩
    have fib' := fiber (f := fun q => ‖f q‖) hS
      (fun r hr q => by rw [hs _ hr, norm_mul, Real.norm_of_nonneg hr.le])
    refine (hi.norm.const_mul (Real.log p.val * c₀)).congr ?_
    filter_upwards [fib'] with q h
    simpa only [norm_indicator_eq_indicator_norm, θ, Function.comp_def] using h.2.symm
  constructor
  · rw [IntegrableOn, μeq, ← IntegrableOn,
      ← integrable_indicator_iff hS.measurableSet,
      integrable_map_measure sm.aestronglyMeasurable m.aemeasurable]
    exact gi
  · rw [μeq, ← integral_indicator hS.measurableSet,
      integral_map m.aemeasurable sm.aestronglyMeasurable, integral_prod _ gi,
      ← integral_const_mul]
    exact integral_congr_ae (fib.mono fun _ h => h.2)

public theorem integrableOn_norm (hS : Shell p S) :
    IntegrableOn (fun q => ‖q‖) S (Λ Plane) :=
  (hS.integral (f := fun q => ‖q‖)
    (fun r hr q => by rw [norm_smul, Real.norm_of_nonneg hr.le])
    (by fun_prop) IsGaussian.integrable_id.norm).1

public theorem integrableOn_inner (hS : Shell p S) (x : Plane) :
    IntegrableOn (fun q => ⟪x, q⟫) S (Λ Plane) :=
  (hS.integral (fun _ _ _ => real_inner_smul_right ..) (by fun_prop)
    (Gaussian.integ x)).1

public theorem integral_inner (hS : Shell p S) (x : Plane) :
    (∫ q in S, ⟪x, q⟫ ∂Λ Plane) = 0 := by
  have i : Integrable (fun q => q) (stdGaussian Plane) := IsGaussian.integrable_id
  rw [(hS.integral (fun _ _ _ => real_inner_smul_right ..) (by fun_prop)
    (Gaussian.integ x)).2,
    _root_.integral_inner i x, integral_id_stdGaussian, inner_zero_right, mul_zero]

variable {s : Finset Plane}

private theorem roof (hS : Shell p S) (hs : s.Nonempty) :
    IntegrableOn (fun q => s.sup' hs (fun x => ⟪x, q⟫)) S (Λ Plane) ∧
      (∫ q in S, s.sup' hs (fun x => ⟪x, q⟫) ∂Λ Plane) =
        Real.log p.val * gwidth s := by
  let f := fun q => s.sup' hs (fun x => ⟪x, q⟫)
  have heq : Gaussian.support s = f := funext (fun _ => dite_eq_left hs)
  have i : Integrable f (stdGaussian Plane) := heq ▸ Gaussian.integrable s
  rw [Gaussian.width_eq, heq, ← mul_assoc]
  have m : Continuous f := Continuous.finset_sup'_apply hs (fun _ _ => by fun_prop)
  refine hS.integral ?_ m.measurable i
  intro r hr q
  refine eq_of_forall_ge_iff fun b => ?_
  simp_rw [real_inner_smul_right]
  rw [Finset.sup'_le_iff, ← le_div_iff₀' hr, Finset.sup'_le_iff]
  simp only [le_div_iff₀' hr]

public theorem integrableOn_sup' (hS : Shell p S) (hs : s.Nonempty) :
    IntegrableOn (fun q => s.sup' hs (fun x => ⟪x, q⟫)) S (Λ Plane) :=
  (roof hS hs).1

public theorem integral_sup' (hS : Shell p S) (hs : s.Nonempty) :
    (∫ q in S, s.sup' hs (fun x => ⟪x, q⟫) ∂Λ Plane) =
        Real.log p.val * gwidth s :=
  (roof hS hs).2

public theorem integral_inner_posPart (hS : Shell p S) (x : Plane) :
    (∫ q in S, ⟪x, q⟫⁺ ∂Λ Plane) = Real.log p.val * ‖x‖ := by
  classical
  have hs : ({x, 0} : Finset Plane).Nonempty := ⟨x, by simp⟩
  have e := hS.integral_sup' hs
  rw [Gaussian.width_pair, dist_zero_right] at e
  simpa [posPart_def] using e

end
end OAI.NumberTheory.BSD.C02.Shell

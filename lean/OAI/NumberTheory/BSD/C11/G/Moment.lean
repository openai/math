module

public import OAI.NumberTheory.BSD.C11.G.Balanced
import OAI.NumberTheory.BSD.C11.G.Moment.Penalty
import OAI.NumberTheory.BSD.C11.Tag.Basic
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.C11.G
namespace Shift

variable {Ω : Type*} [MeasurableSpace Ω]

private structure Trial (c β ε : ℝ) (μ : Measure Ω) (f : Ω → Tag) (v : Ω → ℝ)
    (d : Bool) (n : ℕ) : Prop where
  law : TagLaw c μ f
  vm : Measurable v
  vi : Integrable v μ
  vn : ∀ᵐ x ∂μ, 0 ≤ v x
  safe : ∀ᵐ x ∂μ, Safe d n β ε (f x).T
  transfer :
    let R := fun x => rank d n (f x).T
    let ν := weight d n μ f
    let s := fun x => score d n (f x) (v x)
    (∀ᵐ x ∂μ, 0 < R x) →
    (∫ x, R x ∂μ) = n^2 →
    ν Set.univ = n^2 →
    Sized d ν s →
    Balanced d β (n^2 * ∫ x, Plane.penalty β (f x).g ∂μ) ν s

namespace Trial

variable {c β ε : ℝ} {μ : Measure Ω} {f : Ω → Tag} {v : Ω → ℝ} {d : Bool} {n : ℕ}

section Single
variable (h : Trial c β ε μ f v d n)
include h

local notation "ν" => weight d n μ f
local notation "R" => fun x => rank d n (Tag.T (f x))
local notation "s" => fun x => score d n (f x) (v x)

private lemma pos : ∀ᵐ x ∂μ, 0 < R x :=
  h.safe.mono fun _ hx => one_pos.trans_le hx.rank_ge

private lemma lower : μ ≤ ν := by
  refine withDensity_one.ge.trans (withDensity_mono ?_)
  filter_upwards [h.safe] with x hx
  exact ENNReal.ofReal_one.ge.trans (ENNReal.ofReal_le_ofReal hx.rank_ge)

private lemma lift {E : Type*} [NormedAddCommGroup E] {g : Ω → E} {p : ℝ≥0∞}
    (hg : MemLp g p μ) : MemLp g p ν := by
  obtain ⟨S, hS, hmem⟩ := h.law.T_fin
  obtain ⟨r,hr⟩ := (hS.image (rank d n)).bddAbove
  apply hg.of_measure_le_smul (ENNReal.ofReal_ne_top (r := r))
  rw [← withDensity_const]
  exact withDensity_mono (hmem.mono fun _ hx => ENNReal.ofReal_le_ofReal (hr ⟨_,hx,rfl⟩))

private lemma integral_weight (g : Ω → ℝ) :
    ∫ x, g x ∂ν = ∫ x, R x * g x ∂μ := by
  have hm : Measurable R :=
    (Herm.continuous_det.measurable.comp (measurable_const.add h.law.measurable.snd)).neg
  rw [weight, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.pos] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

private lemma integrable_rmul {g : Ω → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => R x * g x) μ :=
  (h.law.memLp_T_top _).integrable_mul (memLp_one_iff_integrable.mpr hg)

private lemma ms : Measurable s :=
  h.law.measurable.fst.sub
    (h.vm.smul (measurable_inv.comp (measurable_const.add h.law.measurable.snd)))

private lemma outward (X : Plane) (hX : ∀ᵐ x ∂μ, 0 < ⟪X, (matrix d n (f x).T)⁻¹⟫) :
    MemLp (fun x => max ⟪X, s x⟫ 0) 2 ν := by
  have hm : Measurable (fun x => ⟪X, s x⟫) :=
    (continuous_const.inner continuous_id).measurable.comp h.ms
  apply h.lift
  apply (h.law.memLg.const_inner (𝕜 := ℝ) X).mono (hm.max measurable_const).aestronglyMeasurable
  filter_upwards [h.vn, hX] with x hx hX
  rw [score, inner_sub_right, real_inner_smul_right X, Real.norm_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ (mul_nonneg hx hX.le)).trans (le_abs_self _)) (norm_nonneg _)

open Plane

variable [IsProbabilityMeasure μ]

private lemma score_lp {p : ℝ≥0∞} (hp : p ≤ 2) (hv : MemLp v p μ) : MemLp s p μ :=
  (h.law.memLg.mono_exponent hp).sub (hv.smul (r := p) (h.law.memLp_T_top (fun t => (matrix d n t)⁻¹)))

private lemma s_lp_one : MemLp s 1 μ :=
  h.score_lp (by norm_num) (memLp_one_iff_integrable.mpr h.vi)

private lemma sized : Sized d ν s where
  measurable := h.ms
  integrable := (memLp_one_iff_integrable (ε := Plane)).mp (h.lift h.s_lp_one)
  posA := h.outward _ (h.safe.mono fun _ hx => hx.posA)
  negB := by
    simp_rw [← inner_neg_left]
    apply h.outward
    filter_upwards [h.safe] with x hx
    rw [inner_neg_left]
    exact neg_pos.mpr hx.negB

private lemma balanced : Balanced d β (n^2 * ∫ x, penalty β (f x).g ∂μ) ν s := by
  have ie : ∫ x, R x ∂μ = n^2 := by
    rw [← raw_eq (h.law.integrable_T_comp _)]
    simp only [rank_formula, RawMean.sub, RawMean.add, raw_const, RawMean.cmul, h.law.raw_T_entry,
      h.law.raw_det]
    ring
  apply h.transfer h.pos ie _ h.sized
  rw [weight, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.law.integrable_T_comp _)
      (h.pos.mono fun _ hx => hx.le),
    ie, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]

-- Now the A component has both tails controlled, which controls v.
private lemma v_lp : MemLp v 2 μ := by
  let b' t := ⟪A d, (matrix d n t)⁻¹⟫
  have hb : MemLp (fun x => (b' (f x).T)⁻¹) ∞ μ := h.law.memLp_T_top (fun t => (b' t)⁻¹)
  have hs : MemLp (fun x => ⟪A d, s x⟫) 2 μ := h.balanced.memLp_A.mono_measure h.lower
  apply (((h.law.memLg.const_inner (𝕜 := ℝ) (A d)).sub hs).fun_mul (r := 2) hb).ae_eq
  filter_upwards [h.safe] with x hx
  rw [Pi.sub_apply, score, inner_sub_right, real_inner_smul_right (A d), sub_sub_cancel]
  exact mul_inv_cancel_right₀ hx.posA.ne' _

private lemma s_lp : MemLp s 2 μ := h.score_lp le_rfl h.v_lp

private lemma raw_00 : rawMean μ (fun x => R x * s x 0 0) = 0 := by
  let φ := TagLaw.entry 0 0
  change rawMean μ (fun x => R x * φ (s x)) = 0
  have is : Integrable s μ := h.s_lp.integrable (by norm_num)
  rw [raw_eq (h.integrable_rmul (φ.integrable_comp is)),
    ← h.integral_weight, φ.integral_comp_comm h.sized.integrable, h.balanced.mean_zero, map_zero]

private lemma penalty_int : Integrable (fun x => R x * penalty β (s x)) μ :=
  h.integrable_rmul (integrable_penalty h.s_lp _)

private lemma penalty_le :
    n^2 * (∫ x, penalty β (f x).g ∂μ) ≤ ∫ x, R x * penalty β (s x) ∂μ := by
  rw [← h.integral_weight]
  exact h.balanced.le_integral (h.lift h.s_lp)

end Single

variable [IsProbabilityMeasure μ]

section Pair
variable (h : Trial c β ε μ f v false n) (k : Trial c β ε μ f v true n)
include h k

-- Pair the two zero-mean identities; the linear coefficients agree.
private lemma mean (hn : 0 < n) : ∫ x, v x ∂μ = c := by
  have id := raw_congr ((h.safe.and k.safe).mono fun x hx => diff_00 hx.1 hx.2 (v x))
  rw [RawMean.sub, h.raw_00, k.raw_00, sub_self, RawMean.cmul, RawMean.sub, RawMean.sub,
    h.law.raw_cross_entry, h.law.raw_cross_entry, raw_eq h.vi] at id
  have e := (mul_eq_zero.mp id.symm).resolve_left (by positivity)
  norm_num at e
  linear_combination -e

open Plane

-- Pair the two penalty inequalities; the linear coefficients cancel.
private lemma second :
    0 ≤ (∫ x, slack β (f x) (v x) ∂μ) + ε * ∫ x, v x ^ 2 ∂μ := by
  have a := add_le_add h.penalty_le k.penalty_le
  rw [← integral_add h.penalty_int k.penalty_int] at a
  have ip := (integrable_penalty h.law.memLg β).const_mul (n^2)
  have is := integrable_slack h.law h.v_lp β
  have ir := h.v_lp.integrable_sq.const_mul ε
  have b := a.trans (integral_mono_ae (h.penalty_int.add k.penalty_int)
    (((ip.add is).add ir).const_mul 2)
    ((h.safe.and k.safe).mono fun x hx => sum_penalty_le hx.1 hx.2 _))
  rw [integral_const_mul, integral_add' (ip.add is) ir, integral_add' ip is,
    integral_const_mul, integral_const_mul] at b
  linear_combination b/2

end Pair

private lemma finish (ht : ∀ ε, 0 < ε → ∀ d, ∀ᶠ n in atTop, Trial c β ε μ f v d n) :
    LawMoment β c μ f v := by
  obtain ⟨n, hn, h, k⟩ := ((eventually_gt_atTop 0).and
    ((ht 1 one_pos false).and (ht 1 one_pos true))).exists
  refine ⟨h.v_lp, h.mean k hn, ?_⟩
  let g := fun ε => (∫ x, slack β (f x) (v x) ∂μ) + ε * ∫ x, v x ^ 2 ∂μ
  have lim : ContinuousWithinAt g (Set.Ioi 0) 0 :=
    (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
  suffices 0 ≤ g 0 by simpa [g] using this
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨_, h', k'⟩ := ((ht ε hε false).and (ht ε hε true)).exists
  exact h'.second k'

end Trial
end Shift

open Shift in
public theorem momentStep : MomentStep where
  reduce {Ω} _ {β} {c} {μ} _ {f} {v} hl hm hi hn h := by
    apply Trial.finish
    intro ε hε d
    obtain ⟨S,hS,hmem⟩ := hl.T_fin
    have safe : ∀ᶠ n in atTop, ∀ t ∈ S, Safe d n β ε t :=
      (eventually_all_finite hS).mpr (fun _ _ => eventually_safe _ _ _ hε)
    filter_upwards [safe, h d] with n hs ht
    exact ⟨hl, hm, hi, hn, hmem.mono fun _ hx => hs _ hx, ht⟩

end OAI.NumberTheory.BSD.C11.G

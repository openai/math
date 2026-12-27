module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Cusp.CuspArc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Twist
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.VHS.Frames
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Detecting the limit flag by rapid decay

Let `ℓ` be a monodromy-invariant linear functional on a VHS.
To test that it annihilates `F_∞ p`, it suffices to show
it decays exponentially on normalized pure vectors of each
type index ≥ p along the positive ray.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Set Filter Topology Matrix
open scoped Matrix.Norms.Operator

namespace BSD.P6.PoGeo.Bubble
open VHS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ℤ} {B M : Matrix ι ι ℂ} {F : ℂ → Fil ι}

private lemma frame_bound {g : Matrix ι ι ℂ} {G : Fil ι}
    (hg : Frames w G g) (p : ℤ) (ℓ : (ι → ℂ) →ₗ[ℂ] ℂ)
    (C : ℝ) (hc : 0 ≤ C)
    (hb : ∀ i, p ≤ w i → ‖ℓ (g.col i)‖ ≤ C)
    {v} (hv : v ∈ G p) :
    ‖ℓ v‖ ≤ Fintype.card ι * (‖g⁻¹‖ * ‖v‖ * C) := by
  nth_rw 1 [← sum_coords_col hg.isUnit v]
  rw [map_sum]
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  refine (norm_sum_le ..).trans (Finset.sum_le_card_nsmul _ _ _ ?_)
  intro i _
  rw [map_smul, norm_smul]
  by_cases hi : p ≤ w i
  · exact mul_le_mul ((norm_le_pi_norm ..).trans (linfty_opNorm_mulVec ..))
      (hb i hi) (norm_nonneg _) (by positivity)
  rw [hg.mem_iff.mp hv i (lt_of_not_ge hi), norm_zero, zero_mul]
  positivity

/-- The vertical ray, in logarithmic coordinates. -/
@[expose] def vertical (y : ℝ) : ℂ := ⟨0, y⟩

lemma tendsto_vertical : Tendsto vertical atTop (comap Complex.im atTop) :=
  tendsto_comap_iff.mpr tendsto_id

private lemma vertical_bound (h : IsPoly (twist M)) :
    ∃ (n : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ y ≥ (1 : ℝ), ‖twist M (vertical y)‖ ≤ y^n * C := by
  obtain ⟨n, c, hc⟩ := h
  refine ⟨n, ∑ i ∈ Finset.range n, ‖c i‖, by positivity, fun y hy => ?_⟩
  have hn : ‖vertical y‖ = y := by
    simp [Complex.norm_def, vertical, Complex.normSq_apply, Real.sqrt_mul_self (zero_le_one.trans hy)]
  rw [hc, Finset.mul_sum]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [norm_smul, norm_pow, hn]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hy (Finset.mem_range.mp hi).le) (norm_nonneg _)

/-- Rapid decay criterion. -/
lemma rapid_limit (h : Cusp w B M F) (ℓ : (ι → ℂ) →ₗ[ℂ] ℂ) (p : ℤ)
    (inv : ∀ x, ℓ (M *ᵥ x) = ℓ x)
    (K c : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (decay : ∀ᶠ y in atTop, ∀ g, Ortho w B (F (vertical y)) g → ∀ i, p ≤ w i →
      ‖ℓ (g.col i)‖ ≤ K * Real.exp (-c*y)) :
    ∀ v ∈ limitFil w M F p, ℓ v = 0 := by
  obtain ⟨f, f₀, h₀, hf, hf'⟩ := h.isLimitFil
  intro v hv
  let x := f₀⁻¹ *ᵥ v
  let u y := f (vertical y) *ᵥ x
  have tu : Tendsto u atTop (𝓝 v) := by
    have t := tendsto_mulVec (hf.comp tendsto_vertical) (tendsto_const_nhds (x := x))
    rwa [show f₀ *ᵥ x = v from mat_mulVec_inv h₀.isUnit v] at t
  have tv : Tendsto vertical atTop (sector 0) :=
    tendsto_inf.mpr ⟨tendsto_vertical, tendsto_principal.mpr (by simp [vertical])⟩
  obtain ⟨m, hm⟩ := h.ortho_growth 0
  obtain ⟨n, C, hC, hb⟩ := vertical_bound h.quasi.poly
  have tz : Tendsto (fun y : ℝ =>
      (Fintype.card ι * C * K * ‖u y‖) * (y^(m+n) * Real.exp (-c*y))) atTop (𝓝 0) := by
    have t := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m+n : ℕ) c hc
    simp only [Real.rpow_natCast] at t
    simpa only [mul_zero] using (tu.norm.const_mul (Fintype.card ι * C * K)).mul t
  refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto
    (((ℓ.continuous_of_finiteDimensional.tendsto v).comp tu).norm) tz ?_)
  filter_upwards [decay, tendsto_vertical.eventually h.regular,
    tendsto_vertical.eventually hf', tv.eventually hm, eventually_ge_atTop 1]
    with y decay reg frame growth hy
  obtain ⟨g, hg⟩ := reg.polar
  have hu : twist M (vertical y) *ᵥ u y ∈ F (vertical y) p := by
    unfold u
    rw [mulVec_mulVec]
    exact frame.mulVec_mem_iff.mpr (h₀.mem_iff.mp hv)
  have fb := frame_bound hg.toFrames p ℓ _ (by positivity) (decay g hg) hu
  rw [h.quasi.fixed_linear inv] at fb
  refine fb.trans ?_
  have gn : ‖g⁻¹‖ ≤ y^m :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (growth g hg)
  have un : ‖twist M (vertical y) *ᵥ u y‖ ≤ y^n * C * ‖u y‖ :=
    (linfty_opNorm_mulVec ..).trans (mul_le_mul_of_nonneg_right (hb y hy) (norm_nonneg _))
  have : 0 ≤ y := zero_le_one.trans hy
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul gn un (norm_nonneg _) (by positivity)) (by positivity))
    (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

private lemma exp_rate (c : ℝ) (hc : 0 < c) :
    Tendsto (fun y => Real.exp (-c*y)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc)),
      .of_forall (fun _ => Real.exp_pos _)⟩

open scoped Real in
lemma radius_rate (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ∃ c, 0 < c ∧ Tendsto (fun y => Real.exp (-c*y)) atTop (𝓝[>] 0) ∧
      ∀ᶠ y in atTop, ‖Ad.Door.qexp (vertical y)‖ < a * Real.exp (-c*y) ^ n := by
  let c := 2 * π / (n + 1)
  have hc : 0 < c := by unfold c; positivity
  have ht := exp_rate c hc
  refine ⟨c, hc, ht, ?_⟩
  filter_upwards [ht.eventually (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha))] with y hy
  have e : (n + 1 : ℝ) * c = 2 * π := mul_div_cancel₀ _ (by positivity)
  rw [Ad.Door.norm_qexp, ← e,
    show -( ((n : ℝ)+1)*c * (vertical y).im ) = -c*y + n*(-c*y) by show -( _ * y ) = _; ring,
    Real.exp_add, Real.exp_nat_mul]
  exact mul_lt_mul_of_pos_right hy (by positivity)

end BSD.P6.PoGeo.Bubble

end OAI.NumberTheory.BirchSwinnertonDyer

module

public import OAI.MeasureTheory.Langlands.InvariantMapOrZero

public import OAI.Analysis.Langlands.PontryaginAPI
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.Analysis.Langlands.Pontryagin.PontryaginAlgebra
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Smoothing operators on a strongly continuous representation
-/

noncomputable section

set_option autoImplicit false

open Topology Set Function Filter

namespace OAI.Analysis.Langlands.Pontryagin

open MeasureTheory.Langlands

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : G →* H ≃ₗᵢ[ℂ] H)

local notation "B" => H →L[ℂ] H

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

open _root_.MeasureTheory

variable (hU : ∀ v, Continuous (fun x => U x v))

section

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
variable {f : G → ℝ}

open scoped Pointwise

lemma cont_translate (hf : Continuous f) (hc : HasCompactSupport f) (z : G) :
    ContinuousAt (fun x => ∫ y, ‖f (x⁻¹ * y) - f (z⁻¹ * y)‖ ∂μ) z := by
  obtain ⟨K, hK, hz⟩ := exists_compact_mem_nhds z
  refine (continuousOn_integral_of_compact_support
    (hK.mul (show IsCompact (tsupport f) from hc)) ?_ ?_).continuousAt hz
  · apply Continuous.continuousOn
    unfold uncurry
    fun_prop
  · intro x y hx hy
    have h (x : G) (hx : x ∈ K) : f (x⁻¹ * y) = 0 :=
      by_contra fun hn => hy ⟨x, hx, _, subset_tsupport f hn, mul_inv_cancel_left ..⟩
    rw [h x hx, h z (mem_of_mem_nhds hz), sub_self, norm_zero]

omit [TopologicalSpace G] [CompleteSpace H] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [BorelSpace G] [μ.IsHaarMeasure] in
lemma avg_bound (hi : Integrable f μ) (v : H) :
    ‖∫ x, f x • U x v ∂μ‖ ≤ (∫ x, ‖f x‖ ∂μ) * ‖v‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (hi.norm.mul_const _)
    (Eventually.of_forall fun x => by simp [norm_smul])

include hU

omit [CompleteSpace H] [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.IsHaarMeasure] in
lemma avg_integrable [hμ : IsHaarMeasureForMapOrZero μ] (hf : Continuous f) (hc : HasCompactSupport f) (v : H) :
    Integrable (fun x => f x • U x v) μ := by
  let := hμ.haar
  exact (hf.smul (hU v)).integrable_of_hasCompactSupport hc.smul_right

lemma avg (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ a, Smooth U a ∧ ∀ v, a v = ∫ x, f x • U x v ∂μ := by
  have hi := avg_integrable U hU μ hf hc
  let A : H →ₗ[ℂ] H :=
    { toFun := fun v => ∫ x, f x • U x v ∂μ
      map_add' := fun v w => by
        simp only [map_add, smul_add]
        exact integral_add (hi v) (hi w)
      map_smul' := fun c v => by
        simp only [map_smul, RingHom.id_apply, smul_comm _ c, integral_smul] }
  let a : B := A.mkContinuous _ (avg_bound U μ (hf.integrable_of_hasCompactSupport hc))
  have ha (v) : a v = ∫ x, f x • U x v ∂μ := rfl
  refine ⟨a, ⟨?_, ?_⟩, ha⟩
  · intro b hb
    refine ContinuousLinearMap.ext fun v => ?_
    change b (a v) = a (b v)
    rw [ha, ha, ← b.integral_comp_comm (hi v)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [ContinuousLinearMap.map_smul_of_tower]
    exact congrArg (f x • ·) (DFunLike.congr_fun (hb x).symm v)
  · let g (x y : G) := f (x⁻¹ * y)
    have hg (x) : Continuous (g x) := by unfold g; fun_prop
    have hg' (x) : HasCompactSupport (g x) := hc.comp_homeomorph (Homeomorph.mulLeft _)
    have h (x v) : (repOp U x * a) v = ∫ y, g x y • U y v ∂μ := by
      rw [← integral_mul_left_eq_self _ x, mul_apply_eq_comp, ha,
        ← (repOp U x).integral_comp_comm (hi v)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [ContinuousLinearMap.map_smul_of_tower]
      simp only [g, inv_mul_cancel_left, map_mul]
      rfl
    refine continuous_iff_continuousAt.mpr (fun z => tendsto_iff_dist_tendsto_zero.mpr ?_)
    have ht : Tendsto (fun x => ∫ y, ‖g x y - g z y‖ ∂μ) (𝓝 z) (𝓝 0) := by
      simpa [ContinuousAt, g] using cont_translate μ hf hc z
    refine squeeze_zero (fun _ => dist_nonneg) (fun x => ?_) ht
    rw [dist_eq_norm_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
    have hj (x) := avg_integrable U hU μ (hg x) (hg' x) v
    rw [sub_apply, h, h, ← integral_sub (hj x) (hj z)]
    simp_rw [← sub_smul]
    exact avg_bound U μ (((hg x).integrable_of_hasCompactSupport (hg' x)).sub
      ((hg z).integrable_of_hasCompactSupport (hg' z))) v

end

include hU

lemma approx (v : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, Smooth U a ∧ dist (a v) v ≤ ε := by
  borelize G
  let μ := (Measure.haar : Measure G)
  have hc : IsClosed {x | ε ≤ dist (U x v) v} :=
    isClosed_le continuous_const ((hU v).dist continuous_const)
  have hn : 1 ∉ {x | ε ≤ dist (U x v) v} := by simp [hε]
  obtain ⟨b, hb, hb₀, hbc, hbp⟩ := exists_continuous_one_zero_of_isCompact
    isCompact_singleton hc (disjoint_singleton_left.mpr hn)
  have hp : 0 < ∫ x, b x ∂μ := integral_pos_of_integrable_nonneg_nonzero b.continuous
    (b.continuous.integrable_of_hasCompactSupport hbc) (fun x => (hbp x).1)
    (show b 1 ≠ 0 by simp [hb (mem_singleton _)])
  let f (x) := (∫ x, b x ∂μ)⁻¹ * b x
  have hf : Continuous f := continuous_const.mul b.continuous
  have hcf : HasCompactSupport f := hbc.mul_left
  have hfi : Integrable f μ := hf.integrable_of_hasCompactSupport hcf
  have h1 : ∫ x, f x ∂μ = 1 := by simp [f, integral_const_mul, hp.ne']
  obtain ⟨a, ha, ha'⟩ := avg U hU μ hf hcf
  refine ⟨a, ha, ?_⟩
  have heq : a v - v = ∫ x, f x • (U x v - v) ∂μ := by
    simp_rw [smul_sub]
    rw [integral_sub (avg_integrable U hU μ hf hcf v) (hfi.smul_const _),
      integral_smul_const, h1, one_smul, ha']
  rw [dist_eq_norm_sub, heq]
  calc
    _ ≤ ∫ x, f x * ε ∂μ := by
      refine norm_integral_le_of_norm_le (hfi.mul_const _) (Eventually.of_forall fun x => ?_)
      have hfx : 0 ≤ f x := mul_nonneg (by positivity) (hbp x).1
      rw [norm_smul, Real.norm_of_nonneg hfx, ← dist_eq_norm_sub]
      by_cases h : ε ≤ dist (U x v) v
      · simp [f, hb₀ h]
      · gcongr
        exact (lt_of_not_ge h).le
    _ = _ := by rw [integral_mul_const, h1, one_mul]

public lemma tendsto_repr {ι : Type*} {l : Filter ι} {x : ι → G}
    (hx : Tendsto (fun i => bidual G (x i)) l (𝓝 1)) (v : H) :
    Tendsto (fun i => U (x i) v) l (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a, ha, hd⟩ := approx U hU v (show 0 < ε / 3 by positivity)
  have h : Tendsto (fun i => U (x i) (a v)) l (𝓝 (a v)) :=
    ((ContinuousLinearMap.apply ℂ H v).continuous.tendsto a).comp (ha.tendsto U hx)
  filter_upwards [Metric.tendsto_nhds.mp h (ε / 3) (by positivity)] with i hi
  apply lt_of_le_of_lt (dist_triangle4 _ (U (x i) (a v)) (a v) _)
  rw [(U (x i)).isometry.dist_eq, dist_comm v]
  linarith

public lemma exists_vec [Nontrivial H] {V : Set (PontryaginDual G)} (hV : V ∈ 𝓝 1) :
    ∃ v : H, v ≠ 0 ∧ ∀ c : PontryaginDual G, c ∉ V →
      ∀ M : H ≃ₗᵢ[ℂ] H, (∀ x w, U x (M w) = (c x : ℂ) • M (U x w)) → ⟪v, M v⟫_ℂ = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have := norm_pos_iff.mpr hv
  obtain ⟨a, ha, hd⟩ := approx U hU v (half_pos this)
  refine ha.exists_vec U ?_ hV
  rintro rfl
  simp only [zero_apply, dist_zero_left] at hd
  linarith

end OAI.Analysis.Langlands.Pontryagin

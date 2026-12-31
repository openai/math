module

public import OAI.Geometry.PlaneColoring.Fan.StrictBeamCuts

/-! # Rail arrivals -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.PlaneColoring.Fan
open Set Filter _root_.Topology
open scoped InnerProductSpace

/-- Walk from `y` arrives at `x` cutting beam normal θ. -/
def Arrives (y : ℂ) (φ : ℝ) (t : Bool) (x : ℂ) (θ : ℝ) :=
  y + ray φ = x ∧ y = Cut.center x θ t

variable {y x : ℂ} {φ θ : ℝ} {t : Bool}

@[simp] lemma dist_walk (y φ t ε) : dist (walk y φ t ε) y = 1 := dist_add_ray' ..

lemma walk_local {δ : ℝ} {P : ℂ → Prop} (h : ∀ᶠ ε in 𝓝 δ, P (walk y φ t ε)) :
    ∀ᶠ z in 𝓝 (walk y φ t δ), dist z y = 1 → P z := by
  have hr : ∀ᶠ w in map ray (map (shift φ t) (𝓝 δ)), P (y + w) := h
  rw [(isOpenMap_shift φ t).map_nhds_eq (continuous_shift ..).continuousAt, map_ray_nhds,
    eventually_nhdsWithin_iff] at hr
  have hc : Tendsto (fun z => z - y) (𝓝 (walk y φ t δ)) (𝓝 (ray (shift φ t δ))) := by
    simpa [walk] using ((tendsto_id (α := ℂ) (x := 𝓝 (walk y φ t δ))).sub_const y)
  filter_upwards [hc.eventually hr] with z hz he
  rw [dist_eq_norm] at he
  simpa using hz he

namespace Arrives

lemma zero (h : Arrives y φ t x θ) : walk y φ t 0 = x := by
  rw [walk_zero,h.1]

lemma ray_eq (h : Arrives y φ t x θ) :
    ray φ = if t then ray θ else -ray θ := by
  have e := h.1
  rw [h.2,Cut.center] at e
  split at e <;> simp_all <;> linear_combination (norm := abel) e

open scoped Real
local notation "N" => NormedSpace.normalize

private lemma deriv (h : Arrives y φ t x θ) :
    HasDerivAt (walk y φ t) ((π/3) • ray (θ+3/2)) 0 := by
  have d : HasDerivAt (shift φ t) (if t then 1 else -1) 0 := by
    cases t
    · exact (hasDerivAt_id' (0 : ℝ)).neg.const_add _
    · exact (hasDerivAt_id' (0 : ℝ)).const_add _
  have g := ((hasDerivAt_ray φ).scomp_of_eq 0 d (by simp)).const_add y
  rw [ray_add_three_halves,h.ray_eq] at g
  rw [ray_add_three_halves]
  cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, smul_neg,
    neg_smul, one_smul, neg_neg] at g <;> exact g

private lemma slope (h : Arrives y φ t x θ) :
    Tendsto (fun ε => ε⁻¹ • (walk y φ t ε - x)) (𝓝[≠] (0:ℝ))
      (𝓝 ((π/3) • ray (θ+3/2))) := by
  simpa only [zero_add,h.zero] using h.deriv.tendsto_slope_zero

lemma tends (h : Arrives y φ t x θ) :
    Tendsto (walk y φ t) (𝓝[>] 0) (beam x (θ+3/2)) := by
  apply tendsto_beam_iff.mpr
  constructor
  · exact h.1 ▸ tendsto_walk y φ t
  have hp : 0 < π/3 := by positivity
  have hc : ContinuousAt N ((π/3) • ray (θ+3/2)) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr (smul_ne_zero hp.ne' (ray_ne_zero _)))).smul
      continuousAt_id
  have he := hc.tendsto.comp (h.slope.mono_left (nhdsGT_le_nhdsNE _))
  rw [NormedSpace.normalize_smul_of_pos hp,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_ray _)] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact NormedSpace.normalize_smul_of_pos (inv_pos.mpr hε) _

private lemma beam_dots (x : ℂ) (θ : ℝ) :
    ∀ᶠ z in beam x θ, 0 < ⟪z-x, ray θ⟫_ℝ := by
  have hd : 0 < ⟪ray θ, ray θ⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq,norm_ray]; norm_num
  filter_upwards [((tendsto_normalize_beam x θ).inner tendsto_const_nhds).eventually
    (lt_mem_nhds hd)] with z hz
  change 0 < ⟪‖z-x‖⁻¹ • (z-x), ray θ⟫_ℝ at hz
  rw [real_inner_smul_left] at hz
  exact pos_of_mul_pos_right hz (by positivity)

lemma eventually_beam (h : Arrives y φ t x θ) {P : ℂ → Prop}
    (he : ∀ᶠ ε in 𝓝[>] (0:ℝ), P (walk y φ t ε)) :
    ∀ᶠ z in beam x (θ+3/2), dist z y = 1 → P z := by
  have hd : 0 < ⟪(π/3) • ray (θ+3/2), ray (θ+3/2)⟫_ℝ := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,norm_ray]; positivity
  have hs := (h.slope.inner tendsto_const_nhds).eventually (lt_mem_nhds hd)
  have aux : ∀ᶠ z in 𝓝 x, dist z y = 1 → (z ≠ x ∧ 0 < ⟪z-x, ray (θ+3/2)⟫_ℝ → P z) := by
    rw [show 𝓝 x = 𝓝 (walk y φ t 0) by rw [h.zero]]
    apply walk_local
    filter_upwards [eventually_nhdsWithin_iff.mp hs, eventually_nhdsWithin_iff.mp he]
      with ε hε hm hp
    specialize hε (show ε ≠ 0 from fun e => hp.1 (e.symm ▸ h.zero))
    rw [real_inner_smul_left] at hε
    exact hm (inv_pos.mp (pos_of_mul_pos_left hε hp.2.le))
  have ne : ∀ᶠ z in beam x (θ+3/2), z ≠ x := beam_le_nhdsNE _ _ self_mem_nhdsWithin
  filter_upwards [aux.filter_mono (beam_le_nhds _ _),beam_dots x (θ+3/2),ne] with z hz dp ne e
  exact hz e ⟨ne,dp⟩

lemma tends_resplit (h : Arrives y φ t x θ) :
    Tendsto (walk y φ t) (𝓝[>] 0) (Cut.half x θ (!t) true) := by
  have ne : ∀ᶠ ε in 𝓝[>] 0, walk y φ t ε ≠ x :=
    h.tends (beam_le_nhdsNE _ _ self_mem_nhdsWithin)
  refine le_inf h.tends (le_principal_iff.mpr ?_)
  exact ne.mono fun ε hε => Cut.side_of_le hε (by rw [← h.2,dist_walk])

end Arrives
end OAI.Geometry.PlaneColoring.Fan

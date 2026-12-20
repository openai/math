module
public import OAI.NumberTheory.BSD.C10.Stage.Sample
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Pointwise to mean derivative estimates

Right slopes of samplewise template ranks are uniformly bounded on any
fixed ray in covariance variation. Thus derivative upper bounds and
exact right derivatives pass to the sample mean.
-/

public section

set_option autoImplicit false

open Filter Topology MeasureTheory Set

namespace OAI.NumberTheory.BSD.C10

namespace Sample

variable (Ω : Sample)

section

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

theorem mean_of_bounded_convergence [l.NeBot] {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hc : ∀ᶠ i in l, Continuous (f i))
    (C : ℝ) (hb : ∀ᶠ i in l, ∀ x, |f i x| ≤ C)
    (hl : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Integrable g Ω.law ∧ Tendsto (fun i => Ω.mean (f i)) l (𝓝 (Ω.mean g)) := by
  have hi : Integrable g Ω.law := by
    refine Integrable.of_bound ?_ C (.of_forall fun x =>
      le_of_tendsto (hl x).norm (hb.mono fun i hi => hi x))
    obtain ⟨s, hs, hc⟩ := eventually_iff_exists_mem.mp hc
    have := comap_coe_neBot_of_le_principal (le_principal_iff.mpr hs)
    exact aestronglyMeasurable_of_tendsto_ae (comap ((↑) : s → ι) l)
      (f := fun i : s => f i) (fun i => (hc _ i.property).aestronglyMeasurable)
      (.of_forall fun x => (hl x).comp tendsto_comap)
  refine ⟨hi, ?_⟩
  rw [Ω.mean_integral hi]
  exact (tendsto_integral_filter_of_dominated_convergence (μ := Ω.law) (fun _ => C)
    (hc.mono fun _ hi => hi.aestronglyMeasurable)
    (hb.mono fun _ hi => .of_forall hi)
    (integrable_const _) (.of_forall hl)).congr'
    (hc.mono fun i hi => (Ω.mean_eq_cont hi).symm)

theorem eventually_lt_mean_upper [l.NeBot] {f : ι → Ω → ℝ} {g : Ω → ℝ}
    (hc : ∀ᶠ i in l, Continuous (f i))
    (C : ℝ) (hb : ∀ᶠ i in l, ∀ x, |f i x| ≤ C)
    (hg : Continuous g)
    (hl : ∀ x r, g x < r → ∀ᶠ i in l, f i x < r)
    (r : ℝ) (hr : Ω.mean g < r) :
    ∀ᶠ i in l, Ω.mean (f i) < r := by
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have h : Tendsto (fun i => Ω.mean (fun x => max (f i x) (g x))) l (𝓝 (Ω.mean g)) := by
    refine (Ω.mean_of_bounded_convergence (hc.mono fun _ hi => hi.max hg) (max C D)
      (hb.mono fun i hi x => ?_) (fun x => tendsto_order.2 ⟨fun b h => .of_forall fun _ =>
        h.trans_le (le_max_right ..), fun b h => (hl x b h).mono fun _ hi =>
          max_lt hi h⟩)).2
    have : |g x| ≤ D := hD x (mem_univ _)
    cash only [this, hi x]
  filter_upwards [hc, h.eventually (gt_mem_nhds hr)] with i hi hri
  exact (Ω.mean_mono hi (hi.max hg) (fun _ => le_max_left ..)).trans_lt hri

end

end Sample

namespace Project

/-- Uniform local bound on right secants, continuous in sample. -/
structure RayOK {Ω : Sample} (f : ℝ → Ω → ℝ) (C : ℝ) : Prop where
  continuous : ∀ᶠ t in 𝓝[>] (0 : ℝ), Continuous (fun x => (f t x - f 0 x) / t)
  bound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, |(f t x - f 0 x) / t| ≤ C

theorem hasRightDeriv_iff {f : ℝ → ℝ} {d : ℝ} :
    HasDerivWithinAt f d (Ici 0) 0 ↔
    Tendsto (fun t => (f t - f 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have : slope f 0 = fun t => (f t - f 0) / t :=
    funext fun t => by rw [slope_def_field, sub_zero]
  simp [this]

namespace RayOK

variable {Ω : Sample} {f : ℝ → Ω → ℝ} {C : ℝ}

theorem deriv (hf : RayOK f C) {s : Ω → ℝ}
    (hd : ∀ x, HasDerivWithinAt (fun t => f t x) (s x) (Ici 0) 0) :
    Integrable s Ω.law ∧ HasDerivWithinAt (fun t => Ω.mean (f t)) (Ω.mean s) (Ici 0) 0 := by
  rw [hasRightDeriv_iff]
  simpa only [Sample.mean_div_const, Sample.mean_sub] using
    Ω.mean_of_bounded_convergence hf.continuous C hf.bound (fun x =>
      hasRightDeriv_iff.mp (hd x))

theorem deriv_le (hf : RayOK f C) {g : Ω → ℝ} {d : ℝ}
    (hg : Continuous g)
    (hl : ∀ x r, g x < r → ∀ᶠ t in 𝓝[>] (0 : ℝ), (f t x - f 0 x) / t < r)
    (hd : HasDerivWithinAt (fun t => Ω.mean (f t)) d (Ici 0) 0) :
    d ≤ Ω.mean g := by
  by_contra! h
  obtain ⟨r, hr, hr'⟩ := exists_between h
  have h₁ := (hasRightDeriv_iff.mp hd).eventually (lt_mem_nhds hr')
  have h₂ := Ω.eventually_lt_mean_upper hf.continuous C hf.bound hg hl r hr
  obtain ⟨t, ht, ht'⟩ := (h₁.and h₂).exists
  rw [Sample.mean_div_const, Sample.mean_sub] at ht'
  exact ht'.not_gt ht

end RayOK

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ray_lipschitz [ProperSpace E] {Ω : Sample}
    {s : Set E} {X : Ω → E} {f : E → ℝ}
    (hs : IsOpen s) (hc : Continuous X) (hx : ∀ x, X x ∈ s)
    (hf : LocallyLipschitzOn s f) :
    ∃ C : ℝ, ∀ Z : E, RayOK (Ω := Ω) (fun t x => f (X x + t • Z)) (C * ‖Z‖) := by
  obtain ⟨δ, hδ, hs⟩ := (isCompact_range hc).exists_cthickening_subset_open hs
    (range_subset_iff.mpr hx)
  obtain ⟨C, hC⟩ := (hf.mono hs).exists_lipschitzOnWith_of_compact
    (isCompact_range hc).cthickening
  refine ⟨C, fun Z => ?_⟩
  have H0 (x) : X x ∈ Metric.cthickening δ (range X) :=
    Metric.self_subset_cthickening _ (mem_range_self x)
  have H : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, X x + t • Z ∈ Metric.cthickening δ (range X) := by
    have h : ContinuousWithinAt (fun t : ℝ => ‖t • Z‖) (Ioi 0) 0 := by fun_prop
    filter_upwards [h.eventually (gt_mem_nhds (a := δ) (by simpa using hδ))]
      with t ht x
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ (mem_range_self x)
      (by simpa [dist_eq_norm] using ht.le)
  constructor
  · filter_upwards [H] with t ht
    simp only [zero_smul, add_zero]
    exact ((hC.continuousOn.comp_continuous (hc.add continuous_const) ht).sub
      (hC.continuousOn.comp_continuous hc H0)).div_const t
  · filter_upwards [H, self_mem_nhdsWithin] with t ht ht' x
    have ht0 : 0 < t := ht'
    have h := hC.dist_le_mul _ (ht x) _ (H0 x)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht0] at h
    rw [zero_smul, add_zero, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    exact h.trans_eq (by ring)

open Asymptotics

/-- Pass ray derivatives to curved paths with specified tangent. -/
theorem deriv_ray_path {s : Set E} {f : E → ℝ} {X V : E} {γ : ℝ → E} {d : ℝ}
    (hs : s ∈ 𝓝 X) (hf : LocallyLipschitzOn s f)
    (hγ : HasDerivWithinAt γ V (Ici 0) 0) (hx : γ 0 = X)
    (hd : HasDerivWithinAt (fun t : ℝ => f (X + t • V)) d (Ici 0) 0) :
    HasDerivWithinAt (fun t => f (γ t)) d (Ici 0) 0 := by
  obtain ⟨K, u, hu, hK⟩ := hf (mem_of_mem_nhds hs)
  rw [nhdsWithin_eq_nhds.mpr hs] at hu
  have e : (fun t => f (γ t) - f (X + t • V)) =O[𝓝[≥] (0 : ℝ)]
      (fun t => γ t - γ 0 - (t - 0) • V) := by
    rw [hx]
    refine isBigO_iff.mpr ⟨K, ?_⟩
    have h : ContinuousWithinAt (fun t => X + t • V) (Ici 0) (0 : ℝ) := by fun_prop
    filter_upwards [hγ.continuousWithinAt (show u ∈ 𝓝 (γ 0) by rwa [hx]),
      h (show u ∈ 𝓝 _ by simpa using hu)] with t h₁ h₂
    simpa only [dist_eq_norm, sub_zero, sub_add_eq_sub_sub] using hK.dist_le_mul _ h₁ _ h₂
  rw [hasDerivWithinAt_iff_isLittleO]
  convert! (e.trans_isLittleO hγ.isLittleO).add hd.isLittleO using 1
  ext t
  rw [hx, zero_smul, add_zero]
  abel

/-- Choose a point where any existing right derivative would be high enough. -/
theorem choose_point {f : ℝ → ℝ} {z : ℝ} (hz : 0 < z) (hf : ContinuousOn f (Icc 0 z)) :
    ∃ t ∈ Ico 0 z, ∀ {d}, HasDerivWithinAt (fun u => f (t + u)) d (Ici 0) 0 →
      f z - f 0 ≤ z * d := by
  let m := f z - f 0
  let g t := z * f t - m * t
  have : ∃ t ∈ Ico 0 z, IsMinOn g (Icc 0 z) t := by
    obtain ⟨t, ht, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hz.le)
      (f := g) ((continuousOn_const.mul hf).sub (continuousOn_const.mul continuousOn_id))
    rcases ht.2.lt_or_eq with hlt | rfl
    · exact ⟨t, ⟨ht.1, hlt⟩, h⟩
    · have : g 0 = g t := by unfold g m; ring
      exact ⟨0, ⟨le_rfl, hz⟩, fun u hu => this.trans_le (h hu)⟩
  obtain ⟨t, ht, h⟩ := this
  refine ⟨t, ht, fun {d} hd => ?_⟩
  apply ge_of_tendsto ((hasRightDeriv_iff.mp hd).const_mul z)
  filter_upwards [Ioc_mem_nhdsGT (sub_pos.mpr ht.2)] with u hu
  have h' : z * f t - m * t ≤ z * f (t + u) - m * (t + u) :=
    h ⟨add_nonneg ht.1 hu.1.le, by cash only [hu.2]⟩
  rw [add_zero, ← mul_div_assoc, le_div_iff₀ hu.1]
  cash only [h']

end Project
end OAI.NumberTheory.BSD.C10

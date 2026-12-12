module

public import Mathlib.Analysis.Complex.MeanValue
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# Vertical extension test

A variant of `remove_corner` in `OAI.NumberTheory.Transcendence.MumfordTate.Spec.V.Extension`
and in part adapted directly from there (modified).
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.PurePeriod
open Set Filter Topology Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {f : E → F} {x : E}

/-- Holomorphic on parallel lines; already holomorphic along one puncture. -/
lemma vertical (v : E) (hf : ∀ᶠ z : ℂ in 𝓝[≠] 0, AnalyticAt ℂ f (x + z • v))
    (hv : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ (fun z : ℂ => f (y + z • v)) 0) :
    AnalyticAt ℂ f x := by
  let g y (z : ℂ) := f (y + z • v)
  have hh : ∀ᶠ p : E × ℂ in 𝓝 (x,0), AnalyticAt ℂ (g p.1) p.2 := by
    have ht : Tendsto (fun p : E × ℂ => p.1 + p.2 • v) (𝓝 (x,0)) (𝓝 x) := by
      simpa using (show Continuous (fun p : E × ℂ => p.1 + p.2 • v) from by
        fun_prop).tendsto (x,0)
    filter_upwards [ht.eventually hv] with ⟨y,z⟩ h
    change AnalyticAt ℂ (g (y + z • v)) 0 at h
    rw [← sub_self z] at h
    convert h.comp (f := fun w => w-z) (by fun_prop) using 1
    ext w
    dsimp [g]
    rw [add_assoc, ← add_smul]
    congr 3
    abel
  rw [nhds_prod_eq] at hh
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hh
  obtain ⟨r,hr,hrv⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (eventually_nhdsWithin_iff.mp hf))
  have ed : ∀ᶠ y in 𝓝 x, ∀ z ∈ sphere (0:ℂ) r, AnalyticAt ℂ f (y + z • v) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro z hz
    have he := (hrv (sphere_subset_closedBall hz)).2
      (show z ≠ 0 from norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hz]))
    exact ((show Continuous (fun p : E × ℂ => p.1 + p.2 • v) from by
      fun_prop).tendsto (x,z)).eventually he.eventually_analyticAt
  have ha : AnalyticAt ℂ (fun y => Real.circleAverage (g y) 0 r) x := by
    unfold Real.circleAverage
    simp only [← Complex.coe_smul]
    refine analyticAt_const.smul
      (OAI.NumberTheory.Transcendence.Analytic.analyticAt_intervalIntegral ed ?_ ?_)
    · rintro ⟨y,t⟩ ⟨hy,_⟩
      exact ((hy _ (circleMap_mem_sphere 0 hr.le t)).continuousAt.comp
        (f := fun p : E × ℝ => p.1 + circleMap 0 r p.2 • v)
        (by fun_prop)).continuousWithinAt
    · exact fun y hy t _ => (hy _ (circleMap_mem_sphere 0 hr.le t)).comp
        (f := fun w => w + circleMap 0 r t • v) (by fun_prop)
  apply ha.congr
  filter_upwards [hU] with y hy
  have hd z (hz : z ∈ closedBall (0:ℂ) r) : AnalyticAt ℂ (g y) z :=
    @hUV (y,z) ⟨hy, (hrv hz).1⟩
  have d : DiffContOnCl ℂ (g y) (ball 0 |r|) := by
    rw [abs_of_pos hr]
    exact ⟨fun _ hz =>
      (hd _ (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt,
      fun _ hz =>
        (hd _ (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  exact d.circleAverage.trans (by simp [g])

/-- Vertical lines removable. The extension agrees with f wherever continuous nearby. -/
lemma vertical_remove (v : E)
    (hf : ∀ᶠ z : ℂ in 𝓝[≠] 0, AnalyticAt ℂ f (x + z • v))
    (hv : ∀ᶠ y in 𝓝 x, ∃ g : ℂ → F, AnalyticAt ℂ g 0 ∧
      g =ᶠ[𝓝[≠] 0] (fun z => f (y + z • v))) :
    ∃ u : E → F, AnalyticAt ℂ u x ∧ ∀ y, ContinuousAt f y → u y = f y := by
  let u y := limUnder (𝓝[≠] (0 : ℂ)) fun z => f (y + z • v)
  have eq y (h : ContinuousAt f y) : u y = f y := by
    have ht : Tendsto (fun z : ℂ => y + z • v) (𝓝[≠] 0) (𝓝 y) := by
      simpa using (show Continuous (fun z : ℂ => y + z • v) from by fun_prop).continuousAt
        (x := 0) |>.tendsto.mono_left nhdsWithin_le_nhds
    exact (h.tendsto.comp ht).limUnder_eq
  refine ⟨u, vertical v ?_ ?_, eq⟩
  · exact hf.mono fun _ h => h.congr (h.eventually_analyticAt.mono
      fun y hy => (eq y hy.continuousAt).symm)
  filter_upwards [hv] with y hy
  obtain ⟨g,ha,hg⟩ := hy
  apply ha.congr
  have eg : ∀ᶠ z in 𝓝 (0:ℂ), g =ᶠ[𝓝[≠] z] fun w => f (y + w • v) := by
    filter_upwards [(eventually_nhdsWithin_iff.mp hg).eventually_nhds] with z hz
    filter_upwards [hz.filter_mono nhdsWithin_le_nhds,
      nhdsNE_le_cofinite z (show ({0}ᶜ : Set ℂ) ∈ cofinite by simp)] with w hw h0
    exact hw h0
  filter_upwards [eg, ha.eventually_analyticAt] with z hz haz
  have ht : Tendsto (fun w => z+w) (𝓝[≠] 0) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((show Continuous (fun w => z+w) from by fun_prop).tendsto (0:ℂ)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa using hw
  have lim := ((haz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hz).comp ht
  simp only [Function.comp_def, add_smul, ← add_assoc] at lim
  exact lim.limUnder_eq.symm

end OAI.AlgebraicGeometry.ZilberPink.PurePeriod

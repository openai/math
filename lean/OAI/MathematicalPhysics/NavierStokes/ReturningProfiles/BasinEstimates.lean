module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.L4FlowTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpaceTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.DensityTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.RecognitionTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.SpectrumTheory
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.TangentDynamics
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.BasinTheory
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Basin.Transverse
import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Basin.Stable
import OAI.MathematicalPhysics.NavierStokes.SobolevSolution.Dependence

/-!
# Basin theory: uniform estimates and conclusion

We finish Paper V Lemma 7.6 and Theorem 7.7.
-/

open OAI.Analysis
open Fourier.WeightedSobolev VectorCalculus
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace

/-!
## Uniform estimates for fitting and for open basins

Lemma 7.6, Theorem 7.7 and for Corollary 7.9.

* Near compact subsets of the good set for fitting in E: uniform bounds
  on tracking constants and local Lipschitz constants. In particular
  this controls the error in settings near slices, since the settings
  are exact on slices.
* Near compact subsets of an open basin in H: uniform tracking with
  envelope throughout lifespan. For the early part we use regular
  dependence in the strong theory.
-/

theorem TracksBounded.mono {B C : ℝ} {f : E} {a : Settings}
    (h : TracksBounded B f a) (hle : B ≤ C) : TracksBounded C f a where
  toTracksWith := h.toTracksWith.mono hle
  envelope t ht x := (h.envelope t ht x).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

namespace Basin

open Filter Set Topology

/-- Common constant on a neighborhood of a compact set. -/
theorem uniform {X : Type} [TopologicalSpace X] {K : Set X} {p : ℝ → X → Prop}
    (hc : IsCompact K) (h : ∀ x ∈ K, ∃ b : ℝ, ∀ᶠ y in 𝓝 x, ∀ B ≥ b, p B y) :
    ∃ B ≥ 1, ∀ᶠ y in 𝓝ˢ K, p B y := by
  have ev : ∀ᶠ q in atTop ×ˢ 𝓝ˢ K, p q.1 q.2 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro x hx
    obtain ⟨b, hb⟩ := h x hx
    filter_upwards [(eventually_ge_atTop b).prod_mk hb] with _ h using h.2 _ h.1
  exact ((eventually_ge_atTop 1).and ev.curry).exists

/-! ### Fitting -/

section Fit

variable {P : ProfileClass}

theorem uniform_fit [PoseGeometry] {K : Set E} (hc : IsCompact K)
    (h : ∀ x ∈ K, Good P x) :
    ∃ r > 0, ∃ B > 0, ∀ x ∈ K, ∀ f ∈ Metric.ball x r, ∀ g ∈ Metric.ball x r,
      Fits P B f ∧ Good P f ∧
      settingsError (settingsMap f) (settingsMap g) ≤ B * dist f g := by
  -- Apply compactness to the diagonal; this way two-point bounds are uniform too.
  let p (B : ℝ) (z : E × E) := Fits P B z.1 ∧ Good P z.1 ∧
      settingsError (settingsMap z.1) (settingsMap z.2) ≤ B * dist z.1 z.2
  have compact : IsCompact ((fun x => (x, x)) '' K) := hc.image (by fun_prop)
  obtain ⟨B, hB, ev⟩ := uniform compact (p := p) (by
    rintro _ ⟨x, hx, rfl⟩
    have hx := h x hx
    obtain ⟨C, hC, hi⟩ := P.settingsError_le
    obtain ⟨b, hb⟩ := hx.fits
    obtain ⟨L, U, hu, lip⟩ := hx.sub.analytic.hasStrictFDerivAt.exists_lipschitzOnWith
    refine ⟨max b (C * L), ?_⟩
    filter_upwards [prod_mem_nhds hu hu, (hb.and hx.eventually).prod_nhds hb]
    rintro ⟨f, g⟩ hu ⟨⟨⟨hf, ht⟩, hgood⟩, hg⟩ B hB
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp hB
    refine ⟨⟨hf, ht.mono h₁⟩, hgood, (hi _ hf _ hg.1).trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (lip.dist_le_mul f hu.1 g hu.2) hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ dist_nonneg)
  obtain ⟨_, ho, hs, hp⟩ := mem_nhdsSet_iff_exists.mp ev
  obtain ⟨r, hr, h⟩ := compact.exists_thickening_subset_open ho hs
  refine ⟨r, hr, B, zero_lt_one.trans_le hB, fun x hx f hf g hg => ?_⟩
  change p B (f, g)
  exact hp (h (Metric.mem_thickening_iff.mpr
    ⟨(x, x), ⟨x, hx, rfl⟩, by rw [Prod.dist_eq]; exact max_lt hf hg⟩))

variable [SpaceTheory] [FlowTheory] [PoseGeometry]

theorem PoseTube.lipschitz (h : PoseTube P) :
    ∃ δ > 0, ∃ C > 0, ∀ y ∈ P.poses, Metric.ball y δ ⊆ P.basinE ∧
      ∀ f ∈ Metric.ball y δ, ∀ g ∈ Metric.ball y δ,
        settingsError (settingsMap f) (settingsMap g) ≤ C * dist f g := by
  obtain ⟨δ, hδ, B, hB, h⟩ := uniform_fit P.compact h
  exact ⟨δ, hδ, B, hB, fun y hy => ⟨fun f hf => (h y hy f hf f hf).1.basin,
    fun f hf g hg => (h y hy f hf g hg).2.2⟩⟩

variable [RecognitionTheory]

theorem PoseTube.fit (h : PoseTube P) {L : Set Settings}
    (hc : IsCompact L) (hs : L ⊆ P.settings) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∃ B : ℝ, ∀ a ∈ L, ∀ f ∈ Metric.ball (slice a) δ,
      f ∈ P.basinE ∧ TracksWith B f (settingsMap f) ∧ settingsError (settingsMap f) a < ε ∧
        SubmersiveAt (4 + P.b) P.settings settingsMap f := by
  have compact := hc.image_of_continuousOn (P.continuousOn_slice.mono hs)
  obtain ⟨r, hr, B, hB, bound⟩ := uniform_fit compact (P := P) (by
    rintro _ ⟨a, ha, rfl⟩
    exact h.good_slice (hs ha))
  refine ⟨min r (ε/B), by positivity, B, ?_⟩
  intro a ha f hf
  obtain ⟨hf, small⟩ := lt_min_iff.mp (Metric.mem_ball.mp hf)
  obtain ⟨fit, good, err⟩ := bound _ (mem_image_of_mem _ ha) _ hf _ (Metric.mem_ball_self hr)
  have ha := hs ha
  rw [(tracks_slice (a := a) ha.1 (P.returning ha.2.2)).settingsMap_eq] at err
  exact ⟨fit.basin, fit.2, err.trans_lt ((lt_div_iff₀' hB).mp small), good.sub⟩

end Fit

/-! ### Compact families of H launches -/

open FlowTheory

variable [FlowTheory] {f : H}

theorem early {T : ℝ} (ht : 0 ≤ T) (hl : (T : EReal) < life (incl f)) :
    ∃ C : ℝ, ∀ᶠ g in 𝓝 f, ∀ t ∈ Icc 0 T, ∀ x, ‖(S t (incl g)).bcf x‖ ≤ C := by
  rw [life_incl] at hl
  have hw : 2 ≤ (Weight.polynomial 3).order := by decide
  have lwp := SobolevSolution.lwp ℝ hw zero_lt_one 1
  obtain ⟨C, hC⟩ := (lwp.solves hl).bdd
  let emb := HartleySpace.toBoundedContinuous (w := Weight.polynomial 3) (E := R3)
  refine ⟨‖emb‖ * (C+1), ?_⟩
  have c : Continuous fun g : H => ((1 : ℝ), (1 : ℝ), g.val) := by fun_prop
  filter_upwards [(c.tendsto f).eventually (lwp.near ht hl zero_lt_one)]
  rintro g ⟨hlg, hd⟩ t ht x
  have bound : Volterra.Bound 0 T (C+1) (SobolevSolution.solution 1 1 g.val) := by
    simpa using hC.sub hd
  rw [FlowTheory.bcf_incl ht.1 ((EReal.coe_le_coe ht.2).trans_lt hlg)]
  exact (HartleySpace.norm_apply_le hw _ _).trans ((emb.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (bound ht) (norm_nonneg _)))

variable [SpaceTheory] [PoseGeometry] [RecognitionTheory] {P : ProfileClass}

theorem bounded (h : PoseTube P) (hf : f ∈ P.basin) :
    ∃ B, ∀ᶠ g in 𝓝 f, TracksBounded B (incl g) (settingsMap (incl g)) := by
  obtain ⟨ha, b, hb⟩ := h.regularity hf
  have fit := hb.self_of_nhds
  have bp := zero_lt_one.trans_le fit.2.one_le
  obtain ⟨C, hC, τ, hτ, late⟩ := P.envelope bp
  let T (g) := (settingsMap (incl g)).1
  have ht : τ < T f := (late _ _ fit.1 fit.2).1
  obtain ⟨t₀, ht₁, ht₂⟩ := exists_between (sub_lt_self (T f) hτ)
  obtain ⟨D, bd⟩ := early ((sub_pos.mpr ht).trans ht₁).le
    ((EReal.coe_lt_coe ht₂).trans_le fit.2.existsUntil)
  have ct : ContinuousAt T f := (ha.continuousAt.comp incl.continuous.continuousAt).fst
  have ev : ∀ᶠ g in 𝓝 f, T g - τ < t₀ :=
    (ct.sub_const τ).eventually (gt_mem_nhds ht₁)
  let B := max b (max C D)
  have bounds : b ≤ B ∧ C ≤ B ∧ D ≤ B := by rw [← max_le_iff, ← max_le_iff]
  refine ⟨B, ?_⟩
  filter_upwards [incl.continuous.continuousAt.eventually hb, ev, bd] with g hg ht bd
  refine ⟨hg.2.mono bounds.1, ?_⟩
  intro t hm x
  rcases le_or_gt t t₀ with he | he
  · exact (bd t ⟨hm.1, he⟩ x).trans (bounds.2.2.trans (le_mul_of_one_le_right
      (hC.le.trans bounds.2.1) (le_add_of_nonneg_right (by positivity))))
  · exact ((late _ _ hg.1 hg.2).2 t ⟨ht.trans he, hm.2⟩ x).trans
      (mul_le_mul_of_nonneg_right bounds.2.1 (by positivity))

theorem compact_uniform {K : Set H} (hc : IsCompact K)
    (hs : ∀ f ∈ K, ∃ P, PoseTube P ∧ f ∈ P.basin) :
    ∃ B ≥ 1, ∀ᶠ f in 𝓝ˢ K, TracksBounded B (incl f) (settingsMap (incl f)) := by
  apply uniform hc
  intro f hf
  obtain ⟨_, h, hf⟩ := hs f hf
  obtain ⟨b, hb⟩ := bounded h hf
  exact ⟨b, hb.mono fun _ hg _ h => hg.mono h⟩

end Basin

/-! ## Conclusion -/

open Basin

public section

theorem basinTheory [SpaceTheory] [FlowTheory] [DenseTheory] [RecognitionTheory]
    [SpectrumTheory] [TrackingGraphTheory] [PoseGeometry] [TangentDynamics] :
    BasinTheory where
  fit hs := (poseTube hs).fit
  fit_lipschitz hs := (poseTube hs).lipschitz
  realize := realize
  basin_nonempty := Basin.nonempty
  basin_meagre {P} hs := by
    have h₁ := TangentDynamics.Nplus_bound P
    have h₂ := TangentDynamics.N_bound P
    unfold ProfileClass.Stable at hs
    exact meagre (by omega)
  isOpen_basinE hs := (poseTube hs).open_basinE
  isOpen_basin hs := (poseTube hs).open_basin
  analytic_settings hs _ hf := ((poseTube hs).regularity hf).1
  basin_submersion hs := (poseTube hs).submersion
  basin_fiber hs a :=
    SubmersiveAt.fiber (poseTube hs).open_basin (fun _ => (poseTube hs).submersion) a
  compact_uniform hc hs := compact_uniform hc (fun f hf => by
    obtain ⟨P, h, hf⟩ := hs f hf
    exact ⟨P, poseTube h, hf⟩)
  visit hs := (poseTube hs).visit
  countable_stable := by
    have h : {P : ProfileClass | P.Stable}.PairwiseDisjoint ProfileClass.basin :=
      fun P _ _ _ h => P.disjoint_basin h
    exact h.countable_of_isOpen (fun _ hs => (poseTube hs).open_basin)
      (fun P _ => Basin.nonempty P)

end
end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles

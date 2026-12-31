module

public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Diffuse component of a distribution on positive times
-/

@[expose] public section

open Complex Set Filter MeasureTheory
open scoped ContDiff Topology

namespace OAI.NumberTheory.Langlands.Explicit

structure DiffuseMeasure (ν : Measure ℝ) : Prop where
  singleton (x : ℝ) : 0 < x → ν {x} = 0
  tail (x : ℝ) : 0 < x → ν (Ici x) < ⊤

def Diffuse (E : (ℝ → ℂ) → ℂ) : Prop :=
  ∃ ν : Measure ℝ,
    (∀ x : ℝ, 0 < x → ν {x} = 0) ∧
    (∀ x : ℝ, 0 < x → ν (Ici x) < ⊤) ∧
    ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
      tsupport h ⊆ Ioi 0 → ‖E h‖ ≤ ∫ x, ‖h x‖ ∂ν

namespace DiffuseMeasure

variable {ν μ : Measure ℝ}

lemma zero : DiffuseMeasure 0 := ⟨by simp, by simp⟩

lemma add (h : DiffuseMeasure ν) (g : DiffuseMeasure μ) : DiffuseMeasure (ν + μ) where
  singleton x hx := by simp [h.singleton x hx, g.singleton x hx]
  tail x hx := by simp [h.tail x hx, g.tail x hx]

lemma compact (h : DiffuseMeasure ν) {K : Set ℝ} (hc : IsCompact K) (hs : K ⊆ Ioi 0) :
    ν K < ⊤ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  have hm := hc.isLeast_sInf hne
  exact (measure_mono hm.isGLB.1).trans_lt (h.tail _ (hs hm.1))

lemma integrable (h : DiffuseMeasure ν) {f : ℝ → ℂ} (hf : Continuous f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) : Integrable f ν := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  have : IsFiniteMeasure (ν.restrict (tsupport f)) := ⟨by simpa using h.compact hc hs⟩
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).mp
    (Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC))

lemma tendsto_ball (h : DiffuseMeasure ν) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r ↦ ν.real (Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioi_mem_nhds hx)
  have ht := tendsto_measure_biInter_gt (μ := ν) (s := Metric.ball x)
    (fun _ _ ↦ measurableSet_ball.nullMeasurableSet)
    (fun _ _ _ ↦ Metric.ball_subset_ball)
    ⟨r,hr,((measure_mono Metric.ball_subset_closedBall).trans_lt
      (h.compact (isCompact_closedBall ..) hs)).ne⟩
  have hi : (⋂ r > 0, Metric.ball x r) = {x} := by
    ext y
    simp only [mem_iInter, Metric.mem_ball, mem_singleton_iff]
    exact ⟨fun h ↦ dist_le_zero.mp (le_of_forall_gt_imp_ge_of_dense (fun r hr ↦ (h r hr).le)),
      by rintro rfl; simp⟩
  rw [hi, h.singleton _ hx] at ht
  simpa [Measure.real, Function.comp_def] using (ENNReal.tendsto_toReal (by simp)).comp ht

end DiffuseMeasure

lemma diffuse_iff {E} :
    Diffuse E ↔ ∃ ν : Measure ℝ, DiffuseMeasure ν ∧
      ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
        tsupport h ⊆ Ioi 0 → ‖E h‖ ≤ ∫ x, ‖h x‖ ∂ν := by
  constructor
  · rintro ⟨ν,h,g,e⟩; exact ⟨ν,⟨h,g⟩,e⟩
  · rintro ⟨ν,⟨h,g⟩,e⟩; exact ⟨ν,h,g,e⟩

namespace Diffuse

variable {E F : (ℝ → ℂ) → ℂ}

lemma zero : Diffuse (fun _ ↦ 0) := diffuse_iff.mpr ⟨0, .zero, by simp⟩

lemma congr (h : Diffuse E)
    (e : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioi 0 → E f = F f) :
    Diffuse F := by
  obtain ⟨ν,h,g,w⟩ := h
  exact ⟨ν,h,g, fun f a b c ↦ e f a b c ▸ w f a b c⟩

lemma neg (h : Diffuse E) : Diffuse (fun f ↦ -E f) := by
  simpa [Diffuse] using h

lemma add (h : Diffuse E) (g : Diffuse F) : Diffuse (fun f ↦ E f + F f) := by
  rw [diffuse_iff] at h g ⊢
  obtain ⟨ν,hν,e⟩ := h
  obtain ⟨μ,hμ,d⟩ := g
  refine ⟨_, hν.add hμ, fun f a b c ↦ ?_⟩
  rw [integral_add_measure (hν.integrable a.continuous b c).norm
    (hμ.integrable a.continuous b c).norm]
  exact (norm_add_le ..).trans (add_le_add (e _ a b c) (d _ a b c))

lemma sub (h : Diffuse E) (g : Diffuse F) : Diffuse (fun f ↦ E f - F f) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma small (h : Diffuse E) {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, U ⊆ Ioi 0 ∧
      ∀ f, ContDiff ℝ ∞ f → tsupport f ⊆ U → (∀ y, ‖f y‖ ≤ 1) → ‖E f‖ < ε := by
  obtain ⟨ν,hν,w⟩ := diffuse_iff.mp h
  obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ioi_mem_nhds hx)
  obtain ⟨r,hr,hrR,he⟩ := ((eventually_mem_nhdsWithin (s := Ioi 0)).and
    (((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds).and
      ((hν.tendsto_ball hx).eventually (eventually_lt_nhds hε)))).exists
  have hsub := (Metric.ball_subset_ball hrR.le).trans
    (Metric.ball_subset_closedBall (x := x) (ε := R))
  refine ⟨_, Metric.ball_mem_nhds _ hr, hsub.trans hs, fun f hf ht hb ↦ ?_⟩
  refine (w f hf ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _)
    (ht.trans hsub)) (ht.trans (hsub.trans hs))).trans_lt ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball x r)]
  · have hfin := (measure_mono hsub).trans_lt (hν.compact (isCompact_closedBall ..) hs)
    refine (le_trans (le_abs_self _) (norm_setIntegral_le_of_norm_le_const hfin
      (f := fun y ↦ ‖f y‖) (C := 1) (fun y _ ↦ by simpa using hb y))).trans_lt ?_
    simpa
  · exact fun y hy ↦ norm_eq_zero.mpr
      (image_eq_zero_of_notMem_tsupport (fun h ↦ hy (ht h)))

end Diffuse

end OAI.NumberTheory.Langlands.Explicit

module

public import Mathlib.Analysis.Complex.Harmonic.MeanValue
public import Mathlib.Analysis.Complex.Harmonic.Poisson

/-!
# Subharmonic functions on subsets of ℂ

For a closed disk the condition is continuity up to the boundary, subharmonic on the
interior. More generally Subharmonic is contravariant in its set argument for arbitrary subsets
(`Subharmonic.mono`).
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

/-- (Continuous) subharmonic function, formulated via local submean.
On nonopens this means continuous, subharmonic on the interior. -/
structure Subharmonic (f : ℂ → ℝ) (s : Set ℂ) : Prop where
  continuousOn : ContinuousOn f s
  local_le : ∀ z ∈ interior s, ∀ᶠ r in 𝓝[>] (0 : ℝ), f z ≤ circleAverage f z r

namespace Subharmonic

variable {f g : ℂ → ℝ} {s t : Set ℂ} {z : ℂ} {r : ℝ}

theorem mono (hf : Subharmonic f s) (ht : t ⊆ s) : Subharmonic f t :=
  ⟨hf.continuousOn.mono ht, fun z hz ↦ hf.local_le z (interior_mono ht hz)⟩

theorem of_interior (hf : ContinuousOn f s) (hi : Subharmonic f (interior s)) : Subharmonic f s :=
  ⟨hf, by simpa using hi.local_le⟩

theorem of_locally (hf : ContinuousOn f s) (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, Subharmonic f t) :
    Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, ht'⟩ := h z hz
  exact ht'.local_le z (mem_interior_iff_mem_nhds.mpr ht)

theorem small (hz : z ∈ interior s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall z r ⊆ s :=
  (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds <|
    eventually_closedBall_subset (mem_interior_iff_mem_nhds.mp hz)))

theorem congr (hf : Subharmonic f s) (he : EqOn g f s) : Subharmonic g s := by
  refine ⟨hf.continuousOn.congr he, fun z hz ↦ ?_⟩
  filter_upwards [hf.local_le z hz, small hz] with r hr ⟨hr₀, hs⟩
  rw [he (interior_subset hz), circleAverage_congr_sphere (f₂ := f)]
  · exact hr
  · rw [abs_of_pos hr₀]
    exact he.mono (sphere_subset_closedBall.trans hs)

theorem const (a : ℝ) : Subharmonic (fun _ ↦ a) s :=
  ⟨continuousOn_const, by simp [circleAverage_const]⟩

theorem add (hf : Subharmonic f s) (hg : Subharmonic g s) : Subharmonic (fun z ↦ f z + g z) s := by
  refine ⟨hf.continuousOn.add hg.continuousOn, fun z hz ↦ ?_⟩
  filter_upwards [hf.local_le z hz, hg.local_le z hz, small hz] with r hfr hgr ⟨hr₀, hs⟩
  have hs' := sphere_subset_closedBall.trans hs
  rw [circleAverage_fun_add ((hf.continuousOn.mono hs').circleIntegrable hr₀.le)
    ((hg.continuousOn.mono hs').circleIntegrable hr₀.le)]
  exact add_le_add hfr hgr

theorem add_const (hf : Subharmonic f s) (a : ℝ) : Subharmonic (fun z ↦ f z + a) s := hf.add (const a)

theorem sum {ι} {u : Finset ι} {F : ι → ℂ → ℝ} (h : ∀ i ∈ u, Subharmonic (F i) s) :
    Subharmonic (fun z ↦ ∑ i ∈ u, F i z) s := by
  classical
  induction u using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i u hnot ih =>
    simp only [Finset.sum_insert hnot]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)))

theorem nonneg_mul (hf : Subharmonic f s) {a : ℝ} (ha : 0 ≤ a) : Subharmonic (fun z ↦ a * f z) s := by
  refine ⟨continuousOn_const.mul hf.continuousOn, fun z hz ↦ ?_⟩
  filter_upwards [hf.local_le z hz] with r hr
  exact (mul_le_mul_of_nonneg_left hr ha).trans (circleAverage_smul (a := a) (f := f)).symm.le

/-- Local Subharmonic supports suffice. -/
theorem of_support (hf : ContinuousOn f s)
    (h : ∀ z ∈ interior s, ∃ t ∈ 𝓝 z, ∃ g : ℂ → ℝ, Subharmonic g t ∧
      f z ≤ g z ∧ ∀ w ∈ t, g w ≤ f w) : Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  obtain ⟨t, ht, g, hg, he, he'⟩ := h z hz
  have hz' := mem_interior_iff_mem_nhds.mpr ht
  filter_upwards [hg.local_le z hz', small hz, small hz'] with r hgr ⟨hr₀, hs⟩ ⟨_, ht'⟩
  refine he.trans (hgr.trans (circleAverage_mono
    ((hg.continuousOn.mono (sphere_subset_closedBall.trans ht')).circleIntegrable hr₀.le)
    ((hf.mono (sphere_subset_closedBall.trans hs)).circleIntegrable hr₀.le) ?_))
  rw [abs_of_pos hr₀]
  exact fun w hw ↦ he' w (ht' (sphere_subset_closedBall hw))

theorem sup (hf : Subharmonic f s) (hg : Subharmonic g s) : Subharmonic (fun z ↦ max (f z) (g z)) s := by
  refine of_support (hf.continuousOn.sup hg.continuousOn)
    (fun z hz ↦ ⟨s, mem_interior_iff_mem_nhds.mp hz, ?_⟩)
  rcases le_total (f z) (g z) with h | h
  · exact ⟨g, hg, max_le h le_rfl, fun _ _ ↦ le_max_right ..⟩
  · exact ⟨f, hf, max_le le_rfl h, fun _ _ ↦ le_max_left ..⟩

theorem harmonic (hf : ContinuousOn f s) (hi : HarmonicOnNhd f (interior s)) : Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  filter_upwards [small (s := interior s) (by simpa using hz)] with r ⟨hr, hs⟩
  refine (InnerProductSpace.HarmonicOnNhd.circleAverage_eq ?_).symm.le
  rw [abs_of_pos hr]
  exact fun w hw ↦ hi w (hs hw)

theorem harmonicOnNhd (hf : HarmonicOnNhd f s) : Subharmonic f s :=
  harmonic hf.continuousOn (fun w hw ↦ hf w (interior_subset hw))

theorem avg_lt (hr : 0 ≤ r) (hf : ContinuousOn f (sphere z r))
    (hg : ContinuousOn g (sphere z r))
    (hle : ∀ w ∈ sphere z r, f w ≤ g w) (hlt : ∃ w ∈ sphere z r, f w < g w) :
    circleAverage f z r < circleAverage g z r := by
  obtain ⟨w, hw, hw'⟩ := hlt
  obtain ⟨t, ht, rfl⟩ : w ∈ circleMap z r '' Ioc 0 (2 * π) := by
    rwa [image_circleMap_Ioc, abs_of_nonneg hr]
  rw [circleAverage_def, circleAverage_def, smul_eq_mul, smul_eq_mul]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt two_pi_pos
    (hf.comp' (continuous_circleMap ..).continuousOn (fun t _ ↦ circleMap_mem_sphere _ hr t))
    (hg.comp' (continuous_circleMap ..).continuousOn (fun t _ ↦ circleMap_mem_sphere _ hr t))
    (fun t _ ↦ hle _ (circleMap_mem_sphere _ hr t))
    ⟨t, Ioc_subset_Icc_self ht, hw'⟩

/-- Strong maximum principle (local). -/
theorem of_localMax (hf : Subharmonic f s) (hz : z ∈ interior s) (hm : IsLocalMax f z) :
    ∀ᶠ w in 𝓝 z, f w = f z := by
  have h : z ∈ interior (s ∩ {w | f w ≤ f z}) :=
    mem_interior_iff_mem_nhds.mpr (inter_mem (mem_interior_iff_mem_nhds.mp hz) hm)
  obtain ⟨r, hr, hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((hf.local_le z hz).and (small h))
  filter_upwards [ball_mem_nhds z hr] with w hw
  by_cases e : w = z
  · rw [e]
  obtain ⟨hle, hd, hs⟩ := hr' (show dist w z ∈ Ioo 0 r from ⟨dist_pos.mpr e, hw⟩)
  have hs' := sphere_subset_closedBall.trans hs
  by_contra hne
  have hlt := lt_of_le_of_ne (hs' (show w ∈ sphere z (dist w z) from rfl)).2 hne
  exact (avg_lt hd.le (hf.continuousOn.mono (hs'.trans inter_subset_left))
    (continuousOn_const (c := f z)) (fun x hx ↦ (hs' hx).2) ⟨w, rfl, hlt⟩).not_ge
    ((circleAverage_const ..).le.trans hle)

theorem le_const (hf : Subharmonic f s) (hs : IsCompact s) {a : ℝ}
    (h : ∀ w ∈ frontier s, f w ≤ a) : ∀ w ∈ s, f w ≤ a := by
  by_contra! he
  obtain ⟨w, hw, hw'⟩ := he
  obtain ⟨z, hz, hm⟩ := hs.exists_isMaxOn ⟨w, hw⟩ hf.continuousOn
  have hp : a < f z := hw'.trans_le (hm hw)
  have hc : IsClopen (s ∩ f ⁻¹' {f z}) := by
    constructor
    · exact hf.continuousOn.preimage_isClosed_of_isClosed hs.isClosed isClosed_singleton
    · refine isOpen_iff_mem_nhds.mpr ?_
      rintro x ⟨hx, e : f x = f z⟩
      have hi : x ∈ interior s := by
        by_contra hn
        exact hp.not_ge (e.ge.trans (h x ⟨subset_closure hx, hn⟩))
      have hn := mem_interior_iff_mem_nhds.mp hi
      have hmx : IsLocalMax f x :=
        (eventually_mem_set.mpr hn).mono (fun _ hy ↦ (hm hy).trans e.ge)
      exact inter_mem hn ((hf.of_localMax hi hmx).mono (fun _ hy ↦ hy.trans e))
  have heq : s = univ := eq_univ_of_forall fun x ↦
    (show x ∈ s ∩ f ⁻¹' {f z} from (hc.eq_univ ⟨z, hz, rfl⟩).ge (mem_univ x)).1
  rw [heq] at hs
  exact NoncompactSpace.noncompact_univ hs

theorem le_harmonic (hf : Subharmonic f s) (hs : IsCompact s)
    (hg : ContinuousOn g s) (hi : HarmonicOnNhd g (interior s))
    (h : ∀ w ∈ frontier s, f w ≤ g w) : ∀ w ∈ s, f w ≤ g w := by
  simpa [← sub_eq_add_neg] using
    (hf.add (harmonic hg.neg hi.neg)).le_const hs (a := 0) (by simpa [← sub_eq_add_neg])

theorem le_const_closedBall (hf : Subharmonic f (closedBall z r)) (hr : 0 < r) {a : ℝ}
    (h : ∀ w ∈ sphere z r, f w ≤ a) : ∀ w ∈ closedBall z r, f w ≤ a :=
  hf.le_const (isCompact_closedBall ..) (by rwa [frontier_closedBall _ hr.ne'])

theorem le_harmonic_closedBall (hf : Subharmonic f (closedBall z r)) (hr : 0 < r)
    (hg : HarmonicContOnCl g (ball z r))
    (h : ∀ w ∈ sphere z r, f w ≤ g w) :
    ∀ w ∈ closedBall z r, f w ≤ g w :=
  hf.le_harmonic (isCompact_closedBall ..)
    (by rw [← closure_ball _ hr.ne']; exact hg.continuousOn)
    (by rw [interior_closedBall _ hr.ne']; exact hg.harmonicOnNhd)
    (by rwa [frontier_closedBall _ hr.ne'])

end Subharmonic

end OAI.Analysis.Harmonic

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import OAI.Analysis.Harmonic.Subharmonic
import OAI.NumberTheory.Transcendence.Geo.An.Hadamard

/-!
# Poisson extension and analytic approximation; global submean property
-/

@[expose] public section
noncomputable section
namespace OAI.Analysis.Harmonic

open Set Metric Real Filter InnerProductSpace
open scoped Topology ComplexConjugate

/-- Poisson extension of boundary data to closed disk. -/
def poisson (f : ℂ → ℝ) (c : ℂ) (r : ℝ) (z : ℂ) : ℝ :=
  if dist z c < r then circleAverage (poissonKernel c z • f) c r else f z

variable {f g : ℂ → ℝ} {c z : ℂ} {r : ℝ}

namespace poisson

theorem of_ball (hz : z ∈ ball c r) :
    poisson f c r z = circleAverage (poissonKernel c z • f) c r :=
  ite_eq_left (mem_ball.mp hz)

theorem of_sphere (hz : z ∈ sphere c r) :
    poisson f c r z = f z := ite_eq_right (mem_sphere.mp hz).ge.not_gt

theorem of_harmonic (hf : HarmonicContOnCl f (ball c r)) (z : ℂ) :
    poisson f c r z = f z := by
  unfold poisson
  split
  · rename_i hz; exact hf.circleAverage_poissonKernel_smul hz
  · rfl

private theorem denom {w : ℂ} (hz : z ∈ ball c r) (hw : w ∈ sphere c r) :
    w - c - (z - c) ≠ 0 := by
  rw [sub_sub_sub_cancel_right, sub_ne_zero]
  rintro rfl
  exact (mem_ball.mp hz).ne (mem_sphere.mp hw)

private theorem kernel_continuous (hz : z ∈ ball c r) :
    ContinuousOn (herglotzRieszKernel c z) (sphere c r) := by
  rw [herglotzRieszKernel_fun_def]
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hw ↦ denom hz hw)

theorem cInt (hf : ContinuousOn f (sphere c r)) (hz : z ∈ ball c r) :
    CircleIntegrable (poissonKernel c z • f) c r := by
  refine ContinuousOn.circleIntegrable (pos_of_mem_ball hz).le ?_
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact (Complex.continuous_re.comp_continuousOn (kernel_continuous hz)).smul hf

theorem mono (hf : ContinuousOn f (sphere c r)) (hg : ContinuousOn g (sphere c r))
    (hle : ∀ w ∈ sphere c r, f w ≤ g w) (hz : z ∈ closedBall c r) :
    poisson f c r z ≤ poisson g c r z := by
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · rw [of_ball hz, of_ball hz]
    refine circleAverage_mono (cInt hf hz) (cInt hg hz) ?_
    rw [abs_of_pos (pos_of_mem_ball hz)]
    intro w hw
    refine mul_le_mul_of_nonneg_left (hle w hw) ?_
    rw [poissonKernel_def, ← dist_eq_norm, mem_sphere.mp hw, ← dist_eq_norm]
    exact div_nonneg (sub_nonneg.mpr (by gcongr)) (sq_nonneg _)
  · rw [of_sphere hz, of_sphere hz]
    exact hle z hz

theorem congr (h : EqOn f g (sphere c r)) (hz : z ∈ closedBall c r) :
    poisson f c r z = poisson g c r z := by
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · rw [of_ball hz, of_ball hz]
    apply circleAverage_congr_sphere
    rw [abs_of_pos (pos_of_mem_ball hz)]
    intro w hw
    simp [h hw]
  · rw [of_sphere hz, of_sphere hz, h hz]

theorem exists_real_part (hf : ContinuousOn f (sphere c r)) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball c r) ∧
      ∀ z ∈ ball c r, (F z).re = poisson f c r z := by
  let g (z w : ℂ) := herglotzRieszKernel c z w * ↑(f w)
  refine ⟨fun z ↦ circleAverage (g z) c r, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hm := circleMap_mem_sphere c (pos_of_mem_ball hz).le
    have ha := OAI.NumberTheory.Transcendence.Analytic.analyticAt_intervalIntegral (a := 0) (b := 2 * π)
      (f := fun z t ↦ g z (circleMap c r t)) (isOpen_ball.mem_nhds hz)
    rw [show (fun z ↦ circleAverage (g z) c r) = _ from funext (fun _ ↦ circleAverage_def)]
    apply AnalyticAt.const_smul
    apply ha
    · refine ContinuousOn.mul ?_ ?_
      · simp_rw [herglotzRieszKernel_def]
        exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun p hp ↦ denom hp.1 (hm p.2))
      · exact Complex.continuous_ofReal.comp_continuousOn <|
          hf.comp' ((continuous_circleMap ..).comp continuous_snd).continuousOn (fun p _ ↦ hm p.2)
    · intro w hw t _
      simp_rw [g, herglotzRieszKernel_def]
      fun_prop (disch := exact denom hw (hm t))
  · have hg : CircleIntegrable (g z) c r := ContinuousOn.circleIntegrable
      (pos_of_mem_ball hz).le
      ((kernel_continuous hz).mul (Complex.continuous_ofReal.comp_continuousOn hf))
    change Complex.reCLM _ = _
    rw [of_ball hz, ← Complex.reCLM.circleAverage_comp_comm hg,
      poissonKernel_eq_re_herglotzRieszKernel]
    apply circleAverage_congr_sphere
    intro w _
    simp [g]

theorem harmonic (hf : ContinuousOn f (sphere c r)) :
    HarmonicOnNhd (poisson f c r) (ball c r) := by
  obtain ⟨F, hF, he⟩ := exists_real_part hf
  intro z hz
  apply (harmonicAt_congr_nhds (f₂ := fun z ↦ (F z).re) ?_).mpr (hF z hz).harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (he w hw).symm

/-- Barrier touching any strictly higher value at a boundary point. -/
theorem barrier (hf : ContinuousOn f (sphere c r)) (hz : z ∈ sphere c r)
    {a : ℝ} (ha : f z < a) :
    ∃ g : ℂ → ℝ, (∀ w, HarmonicAt g w) ∧ (∀ w ∈ sphere c r, f w ≤ g w) ∧ g z < a := by
  let G (w : ℂ) := 2 * (z - w) * conj (z - c)
  have hG (w) (hw : w ∈ sphere c r) : (G w).re = dist w z ^ 2 := by
    have h : Complex.normSq (z - c) = Complex.normSq (w - c) := by
      simp [Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hz, mem_sphere.mp hw]
    rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
    simp [G, Complex.normSq_apply] at h ⊢
    linear_combination h
  obtain ⟨b, hfb, hba⟩ := exists_between ha
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.mp (hf z hz) (b - f z) (sub_pos.mpr hfb)
  obtain ⟨C, hC⟩ := ((isCompact_sphere c r).image_of_continuousOn hf).bddAbove
  let B := |C - b| / δ ^ 2
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨fun w ↦ b + B * (G w).re, fun w ↦ ?_, fun w hw ↦ ?_, by simp [hG z hz, hba]⟩
  · have h : AnalyticAt ℂ G w := by unfold G; fun_prop
    exact (harmonicAt_const b).add (h.harmonicAt_re.const_smul (c := B))
  · simp only [hG w hw]
    rcases lt_or_ge (dist w z) δ with hd | hd
    · have hi := hδ' hw hd
      rw [Real.dist_eq] at hi
      exact (by linarith only [(abs_lt.mp hi).2] : f w ≤ b).trans
        (le_add_of_nonneg_right (by positivity))
    · apply (hC (mem_image_of_mem f hw)).trans
      rw [← sub_le_iff_le_add']
      calc
        _ ≤ |C - b| := le_abs_self _
        _ = B * δ ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := by gcongr

theorem continuousOn (hf : ContinuousOn f (sphere c r)) :
    ContinuousOn (poisson f c r) (closedBall c r) := by
  intro z hz
  rcases (mem_closedBall.mp hz).lt_or_eq with hz | hz
  · exact (harmonic hf z hz).1.continuousAt.continuousWithinAt
  change Tendsto _ _ _
  rw [of_sphere hz, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨g, hg, hle, hlt⟩ := barrier hf.neg hz (neg_lt_neg ha)
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((hg z).1.continuousAt.eventually (gt_mem_nhds hlt))] with w hw hl
    have hh : HarmonicContOnCl (-g) (ball c r) :=
      HarmonicOnNhd.harmonicContOnCl (fun x _ ↦ (hg x).neg)
    calc
      _ < (-g) w := by simpa using neg_lt_neg (show g w < -a from hl)
      _ = poisson (-g) c r w := (of_harmonic hh w).symm
      _ ≤ _ := mono (fun x _ ↦ (hg x).neg.1.continuousAt.continuousWithinAt) hf
        (fun x hx ↦ neg_le.mp (hle x hx)) hw
  · intro a ha
    obtain ⟨g, hg, hle, hlt⟩ := barrier hf hz ha
    filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      ((hg z).1.continuousAt.eventually (gt_mem_nhds hlt))] with w hw hl
    exact (mono hf (fun x _ ↦ (hg x).1.continuousAt.continuousWithinAt) hle hw).trans_lt
      ((of_harmonic (HarmonicOnNhd.harmonicContOnCl (fun x _ ↦ hg x)) w).trans_lt hl)

theorem harmonicContOnCl (hf : ContinuousOn f (sphere c r)) :
    HarmonicContOnCl (poisson f c r) (ball c r) :=
  ⟨harmonic hf, (continuousOn hf).mono closure_ball_subset_closedBall⟩

theorem center (hf : ContinuousOn f (sphere c r)) (hr : 0 < r) :
    poisson f c r c = circleAverage f c r := by
  rw [← InnerProductSpace.HarmonicContOnCl.circleAverage_eq (f := poisson f c r) (c := c) (R := r)]
  · exact circleAverage_congr_sphere (by rw [abs_of_pos hr]; exact fun _ hw ↦ of_sphere hw)
  · rw [abs_of_pos hr]
    exact harmonicContOnCl hf

/-- Approximate from above by the real part of an analytic function on a slightly
larger disk. -/
theorem exists_analytic_closedBall (hr : 0 < r) (hf : ContinuousOn f (sphere c r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall c r) ∧
      ∀ z ∈ closedBall c r, (F z).re ∈ Ioo (poisson f c r z) (poisson f c r z + ε) := by
  obtain ⟨G, hG, he⟩ := exists_real_part hf
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall c r).uniformContinuousOn_of_continuous (continuousOn hf))
      (ε/2) (half_pos hε)
  obtain ⟨t, ht, ht'⟩ := exists_between (show 0 < min 1 (δ / r) by positivity)
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp ht'
  let g (z : ℂ) := c + ↑(1 - t : ℝ) * (z - c)
  have hm : MapsTo g (closedBall c r) (ball c r) := by
    intro z hz
    simp only [g, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht₁.le)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz)
      (sub_nonneg.mpr ht₁.le)).trans_lt (by nlinarith [mul_pos ht hr])
  refine ⟨fun z ↦ G (g z) + ↑(ε / 2), ?_, fun z hz ↦ ?_⟩
  · exact (hG.comp (fun _ _ ↦ by unfold g; fun_prop) hm).add analyticOnNhd_const
  · have h : dist z (g z) < δ := by
      rw [dist_eq_norm, show z - g z = ↑t * (z - c) from by unfold g; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) ht.le).trans_lt
        ((lt_div_iff₀ hr).mp ht₂)
    have hd := hδ' z hz _ (ball_subset_closedBall (hm hz)) h
    rw [Real.dist_eq, abs_lt] at hd
    simp only [Complex.add_re, Complex.ofReal_re, he _ (hm hz)]
    constructor <;> linarith only [hd]

theorem exists_analytic (hr : 0 < r) (hf : ContinuousOn f (sphere c r))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (closedBall c r) ∧
      ∀ z ∈ sphere c r, (F z).re ∈ Ioo (f z) (f z + ε) := by
  obtain ⟨F, hF, he⟩ := exists_analytic_closedBall hr hf hε
  refine ⟨F, hF, fun z hz ↦ ?_⟩
  simpa only [of_sphere hz] using he z (sphere_subset_closedBall hz)

end poisson

namespace Subharmonic

variable {s : Set ℂ}

theorem le_poisson (hf : Subharmonic f (closedBall c r)) (hr : 0 < r) :
    ∀ z ∈ closedBall c r, f z ≤ poisson f c r z :=
  hf.le_harmonic_closedBall hr
    (poisson.harmonicContOnCl (hf.continuousOn.mono sphere_subset_closedBall))
    (fun _ hz ↦ (poisson.of_sphere hz).ge)

theorem le_avg (hf : Subharmonic f (closedBall c r)) (hr : 0 < r) :
    f c ≤ circleAverage f c r :=
  (hf.le_poisson hr _ (mem_closedBall_self hr.le)).trans
    (poisson.center (hf.continuousOn.mono sphere_subset_closedBall) hr).le

theorem le (hf : Subharmonic f s) (hr : 0 < r) (hs : closedBall c r ⊆ s) :
    f c ≤ circleAverage f c r :=
  (hf.mono hs).le_avg hr

theorem of_le (hf : ContinuousOn f s)
    (h : ∀ c : ℂ, ∀ r > 0, closedBall c r ⊆ s → f c ≤ circleAverage f c r) : Subharmonic f s := by
  refine ⟨hf, fun z hz ↦ ?_⟩
  filter_upwards [small hz] with r ⟨hr, hs⟩ using h z r hr hs

theorem of_compare (hf : ContinuousOn f s)
    (h : ∀ c : ℂ, ∀ r > 0, closedBall c r ⊆ s → ∀ F : ℂ → ℂ,
      AnalyticOnNhd ℂ F (closedBall c r) → (∀ z ∈ sphere c r, f z < (F z).re) →
      f c ≤ (F c).re) : Subharmonic f s := by
  refine of_le hf (fun c r hr hs ↦ ?_)
  have hc := hf.mono (sphere_subset_closedBall.trans hs)
  rw [← poisson.center hc hr]
  refine le_of_forall_pos_le_add (fun ε hε ↦ ?_)
  obtain ⟨F, hF, he⟩ := poisson.exists_analytic_closedBall hr hc hε
  refine (h c r hr hs F hF ?_).trans (he c (mem_closedBall_self hr.le)).2.le
  intro z hz
  exact (poisson.of_sphere hz).symm.trans_lt (he z (sphere_subset_closedBall hz)).1

theorem le_analytic (hf : Subharmonic f (closedBall c r)) (hr : 0 < r) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (closedBall c r)) (h : ∀ z ∈ sphere c r, f z ≤ (F z).re) :
    ∀ z ∈ closedBall c r, f z ≤ (F z).re :=
  hf.le_harmonic_closedBall hr (HarmonicOnNhd.harmonicContOnCl
    (fun z hz ↦ (hF z (closure_ball_subset_closedBall hz)).harmonicAt_re)) h

/-- Each subdisk has a Subharmonic minorant, arbitrarily close at the center. It suffices to be
minorant on the bounding circle. -/
theorem of_minorant (hf : ContinuousOn f s)
    (h : ∀ c : ℂ, ∀ r > 0, closedBall c r ⊆ s → ∀ ε > 0, ∃ g : ℂ → ℝ,
      Subharmonic g (closedBall c r) ∧ (∀ z ∈ sphere c r, g z ≤ f z + ε) ∧ f c ≤ g c + ε) :
    Subharmonic f s := by
  refine of_compare hf (fun c r hr hs F hF he ↦ le_of_forall_pos_le_add (fun ε hε ↦ ?_))
  obtain ⟨g, hg, hi, hj⟩ := h c r hr hs _ (half_pos hε)
  have h' : g c + -(ε / 2) ≤ (F c).re := (hg.add_const _).le_analytic hr hF
    (fun z hz ↦ by linarith only [he z hz, hi z hz]) c (mem_closedBall_self hr.le)
  linarith only [h', hj]

theorem uniform_lim {ι} {l : Filter ι} [l.NeBot] {F : ι → ℂ → ℝ}
    (h : TendstoUniformlyOn F f l s) (hF : ∀ᶠ i in l, Subharmonic (F i) s) : Subharmonic f s := by
  refine of_minorant (h.continuousOn (hF.mono (fun _ hi ↦ hi.continuousOn)).frequently)
    (fun c r hr hs ε hε ↦ ?_)
  obtain ⟨i, hi, he⟩ := (hF.and (Metric.tendstoUniformlyOn_iff.mp h ε hε)).exists
  simp only [Real.dist_eq, abs_lt] at he
  refine ⟨F i, hi.mono hs, fun z hz ↦ ?_, ?_⟩
  · linarith only [he z (hs (sphere_subset_closedBall hz))]
  · linarith only [he c (hs (mem_closedBall_self hr.le))]

end Subharmonic

end OAI.Analysis.Harmonic

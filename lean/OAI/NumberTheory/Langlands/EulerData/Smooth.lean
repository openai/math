module

public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import OAI.NumberTheory.Langlands.EulerData.TestBounds
public import OAI.Analysis.Langlands.LaplaceConvolution
public import OAI.Analysis.Langlands.LaplaceVerticalStrips
public import OAI.NumberTheory.Langlands.EulerData.StripSpectrum

/-!
# Cutting and mollifying tests

Here is the approximation argument we use, slightly different from P3.
For `h` with sufficient decay, convolved with a smooth bump, the trace formula
follows from the compact-support case by cutting `h` off before convolving.
Indeed on the spectral side the Laplace transform factors, and the factor from
the bump suffices for dominated convergence. Now let the bump shrink to a point.
If we know summability on the spectral side for `h`, we again have dominated
convergence (the Laplace transforms of the bumps are uniformly bounded).
On the local side we only need uniform local Lipschitz and global decay estimates.
The resulting extension of the trace formula is `trace_bounds`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EulerData

open Analysis.Langlands

open Set Filter Complex MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace TestBounds

open ContDiffBump ContinuousLinearMap
open scoped Convolution

def delta (n : ℕ) : ℝ := 1 / (n+1)

lemma delta_pos (n : ℕ) : 0 < delta n := by unfold delta; positivity

/-- Bump supported between δ/3 and δ. -/
def bump (n : ℕ) : ContDiffBump (2 * delta n / 3) :=
  ⟨delta n / 6, delta n / 3, by linarith [delta_pos n], by linarith [delta_pos n]⟩

def moll (n : ℕ) (h : ℝ → ℂ) : ℝ → ℂ :=
  (bump n).normed volume ⋆[lsmul ℝ ℝ] h

def phi (n : ℕ) : ℝ → ℂ := fun x ↦ (bump n).normed volume x

lemma smooth_phi (n : ℕ) : ContDiff ℝ ∞ (phi n) :=
  ofRealCLM.contDiff.comp (bump n).contDiff_normed

lemma compact_phi (n : ℕ) : HasCompactSupport (phi n) :=
  (bump n).hasCompactSupport_normed.comp_left ofReal_zero

private lemma span_of_supp {n : ℕ} {x : ℝ} (hx : (bump n).normed volume x ≠ 0) :
    delta n / 3 ≤ x ∧ |x| < delta n := by
  change x ∈ Function.support ((bump n).normed volume) at hx
  rw [support_normed_eq, Metric.mem_ball, Real.dist_eq] at hx
  change |x - 2 * delta n / 3| < delta n / 3 at hx
  rw [abs_lt] at hx ⊢
  constructor
  · linarith
  · constructor <;> linarith

private lemma supp {n : ℕ} {x : ℝ} (hx : (bump n).normed volume x ≠ 0) : |x| ≤ 1 :=
  (span_of_supp hx).2.le.trans (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
    (by simp : (1 : ℝ) ≤ n + 1) |>.trans (by norm_num))

lemma positive_phi (n : ℕ) : tsupport (phi n) ⊆ Ioi 0 := by
  refine subset_trans (closure_minimal ?_ isClosed_Ici) (Ici_subset_Ioi.mpr (by linarith [delta_pos n] : 0 < delta n/3))
  intro x hx
  exact (span_of_supp (fun e ↦ hx (by rw [phi, e, ofReal_zero]))).1

private lemma bump_bound (n : ℕ) (f : ℝ → ℂ) (B : ℝ) (hf : ∀ x, |x| ≤ 1 → ‖f x‖ ≤ B) :
    ‖∫ x, (bump n).normed volume x • f x‖ ≤ B := by
  apply (norm_integral_le_of_norm_le
    ((((bump n).continuous_normed (μ := volume)).integrable_of_hasCompactSupport
      (bump n).hasCompactSupport_normed).mul_const B)
    (ae_of_all _ fun x ↦ ?_)).trans
  · rw [integral_mul_const, integral_normed, one_mul]
  · rw [norm_smul, Real.norm_of_nonneg (nonneg_normed ..)]
    by_cases hx : (bump n).normed volume x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hf x (supp hx)) (nonneg_normed ..)

variable {a C L : ℝ} {h : ℝ → ℂ} {z : ℂ}

lemma laplace_phi_bound (n : ℕ) (hz : |z.re| ≤ 1/2) :
    ‖laplace (phi n) z‖ ≤ Real.exp (1/2) := by
  have e : (fun x : ℝ ↦ exp (z*x) • phi n x) =
      fun x ↦ (bump n).normed volume x • exp (z*x) := by
    ext x : 1
    simp [phi, real_smul, mul_comm]
  rw [laplace_eq_integral, e]
  apply bump_bound
  intro x hx
  simp only [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, Real.exp_le_exp]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans hz

lemma moll_eq (n : ℕ) (h : ℝ → ℂ) (x : ℝ) :
    moll n h x = ∫ t, (bump n).normed volume t • h (x-t) := rfl

lemma laplace_moll (hh : TestBounds a C L 2 h) (n : ℕ) (hz : |z.re| ≤ 1/2) :
    laplace (moll n h) z = laplace (phi n) z * laplace h z := by
  exact laplace_mul_convolution
    (laplaceIntegrable_of_compact (smooth_phi n).continuous (compact_phi n) z)
    (hh.laplaceIntegrable hz)

lemma smooth_moll (hh : TestBounds a C L 2 h) (n : ℕ) : ContDiff ℝ ∞ (moll n h) :=
  (bump n).hasCompactSupport_normed.contDiff_convolution_left _
    (bump n).contDiff_normed hh.integrable.locallyIntegrable

lemma bounds_moll (hh : TestBounds a C L 2 h) (n : ℕ) :
    TestBounds a (C * Real.exp a) L 1 (moll n h) where
  half_lt := hh.half_lt
  measurable := (hh.smooth_moll n).continuous.measurable
  decay x := by
    rw [moll_eq]
    apply bump_bound
    intro t ht
    apply (hh.decay _).trans
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hh.nonneg
    have hxt : |x| - 1 ≤ |x-t| := by linarith [abs_sub_abs_le_abs_sub x t]
    linarith [mul_le_mul_of_nonneg_left hxt hh.pos.le]
  lip {x y} hx hy := by
    have hi (x : ℝ) : Integrable (fun t ↦ (bump n).normed volume t • h (x-t)) :=
      (bump n).hasCompactSupport_normed.convolutionExists_left
        (lsmul ℝ ℝ) (bump n).continuous_normed hh.integrable.locallyIntegrable x
    rw [moll_eq, moll_eq, ← integral_sub (hi x) (hi y)]
    simp only [← smul_sub]
    apply bump_bound
    intro t ht
    apply (hh.lip ?_ ?_).trans
    · rw [sub_sub_sub_cancel_right]
    · linarith [abs_sub x t]
    · linarith [abs_sub y t]

lemma tendsto_moll (hcont : Continuous h) (x : ℝ) :
    Tendsto (fun n ↦ moll n h x) atTop (𝓝 (h x)) := by
  apply MeasureTheory.convolution_tendsto_right
    (Eventually.of_forall fun n ↦ (bump n).nonneg_normed)
    (Eventually.of_forall fun n ↦ (bump n).integral_normed) _
    (Eventually.of_forall fun _ ↦ hcont.aestronglyMeasurable)
    ((hcont.tendsto x).comp tendsto_snd) tendsto_const_nhds
  rw [tendsto_smallSets_iff]
  intro s hs
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hs
  have hδ : Tendsto delta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hδ.eventually (gt_mem_nhds hε)] with n hn y hy
  apply hε'
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  exact (span_of_supp hy).2.trans hn

def cutoff (k : ℕ) (h : ℝ → ℂ) : ℝ → ℂ :=
  (Icc (-(2+k : ℝ)) (2+k)).indicator h

lemma bounds_cutoff (hh : TestBounds a C L 2 h) (k : ℕ) :
    TestBounds a C L 2 (cutoff k h) :=
  hh.cut (by simp)

lemma compact_moll_cutoff (n k : ℕ) (h : ℝ → ℂ) :
    HasCompactSupport (moll n (cutoff k h)) :=
  (bump n).hasCompactSupport_normed.convolution _
    (HasCompactSupport.intro isCompact_Icc (fun _ hx ↦ indicator_of_notMem hx _))

lemma positive_moll_cutoff (n k : ℕ) (hz : ∀ x, x ≤ 0 → h x = 0) :
    tsupport (moll n (cutoff k h)) ⊆ Ioi 0 := by
  have hl : 0 < delta n / 3 := by linarith [delta_pos n]
  refine subset_trans (closure_minimal ?_ isClosed_Ici) (Ici_subset_Ioi.mpr hl)
  intro x hx
  contrapose! hx
  have hxl : x < delta n / 3 := lt_of_not_ge hx
  rw [Function.notMem_support, moll_eq]
  refine integral_eq_zero_of_ae (ae_of_all _ (fun t ↦ ?_))
  by_cases ht : (bump n).normed volume t = 0
  · simp [ht]
  simp [cutoff, Set.indicator, hz (x-t) (by linarith [(span_of_supp ht).1])]

lemma tendsto_moll_cutoff (n : ℕ) (h : ℝ → ℂ) (x : ℝ) :
    Tendsto (fun k ↦ moll n (cutoff k h) x) atTop (𝓝 (moll n h x)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with k hk
  rw [moll_eq, moll_eq]
  congr 1
  ext t : 1
  by_cases ht : (bump n).normed volume t = 0
  · simp [ht]
  rw [cutoff, indicator_of_mem]
  exact abs_le.mp (by linarith [abs_sub x t, supp ht])

end TestBounds

section

variable {K : Type} [Field K] [NumberField K]

/-- Trace formula, including absolute convergence on both sides. -/
structure TraceIdentity (D : EulerData K) (m : ℂ → ℕ) (b : ℝ → ℕ) (h : ℝ → ℂ) : Prop where
  prime : Summable (D.primeTerm h)
  prime_adjoint : Summable (D.primeTerm (fun x ↦ conj (h (-x))))
  arch (μ : ℂ) (hμ : μ ∈ D.shifts) : ArchIntegrable μ h
  arch_adjoint (μ : ℂ) (hμ : μ ∈ D.shifts) : ArchIntegrable μ (fun x ↦ conj (h (-x)))
  integrable (z : ℂ) : |z.re| ≤ 1/2 → LaplaceIntegrable h z
  trace : HasSum (fun z ↦ (stripSigned m b z : ℂ) * laplace h (z-1/2)) (-D.trace h)

end

namespace HasPositiveSpectrum

open TestBounds

variable {K : Type} [Field K] [NumberField K] {D : EulerData K} {m : ℂ → ℕ} {b : ℝ → ℕ}
  (sp : D.HasPositiveSpectrum m b) (hD : D.Tempered)

private def term (m : ℂ → ℕ) (b : ℝ → ℕ) (h : ℝ → ℂ) (z : ℂ) :=
  (stripSigned m b z : ℂ) * laplace h (z - 1/2)

include sp

lemma signed_abs (z : ℂ) (hz : stripSigned m b z ≠ 0) : |(z-1/2).re| ≤ 1/2 := by
  obtain ⟨hl, hr⟩ := sp.signed_strip z hz
  simp
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {a C L : ℝ} {h : ℝ → ℂ}

include hD

private lemma trace_limit {g : ℕ → ℝ → ℂ}
    (hg : ∀ n, TestBounds a C L 1 (g n))
    (ht : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (h x)))
    (he : ∀ n, ∑' z, term m b (g n) z = -D.trace (g n))
    {B : ℂ → ℝ} (hB : Summable B)
    (hb : ∀ n z, ‖term m b (g n) z‖ ≤ B z) :
    ∑' z, term m b h z = -D.trace h := by
  refine tendsto_nhds_unique (tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n ↦ term m b (g n)) hB ?_
    (Eventually.of_forall hb)) ?_
  · intro z
    by_cases hz : stripSigned m b z = 0
    · simp [term, hz]
    exact tendsto_const_nhds.mul (tendsto_laplace hg ht (sp.signed_abs z hz))
  · simp_rw [he]
    exact (tendsto_trace hD hg le_rfl ht).neg

private lemma trace_moll (hh : TestBounds a C L 2 h)
    (hz : (∀ x, x ≤ 0 → h x = 0) ∨ D.HasStripSpectrum m b) (n : ℕ) :
    ∑' z, term m b (moll n h) z = -D.trace (moll n h) := by
  have hs : Summable (term m b (phi n)) :=
    (sp.trace _ (smooth_phi n) (compact_phi n) (positive_phi n)).summable
  refine trace_limit sp hD (fun k ↦ (hh.bounds_cutoff k).bounds_moll n)
    (tendsto_moll_cutoff n h)
    ?_ (hs.norm.mul_right (laplaceBound a C)) ?_
  · intro k
    have hsm := (hh.bounds_cutoff k).smooth_moll n
    have hc := compact_moll_cutoff n k h
    rcases hz with hz|full
    · exact (sp.trace _ hsm hc (positive_moll_cutoff n k hz)).tsum_eq
    · exact (full.trace _ hsm hc).tsum_eq
  intro k z
  by_cases hz : stripSigned m b z = 0
  · simp [term, hz]
  have hu := sp.signed_abs z hz
  rw [term, (hh.bounds_cutoff k).laplace_moll n hu, ← mul_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hh.bounds_cutoff k).norm_laplace_le hu) (norm_nonneg _)

/-- Extension of the trace to tests with sufficient exponential decay,
local Lipschitz regularity and convergent spectral sum. -/
lemma trace_bounds (hh : TestBounds a C L 2 h) (hc : Continuous h)
    (hz : (∀ x, x ≤ 0 → h x = 0) ∨ D.HasStripSpectrum m b)
    {S : ℂ}
    (hs : HasSum (fun z ↦ (stripSigned m b z : ℂ) * laplace h (z-1/2)) S) :
    S = -D.trace h := by
  change HasSum (term m b h) S at hs
  rw [← hs.tsum_eq]
  refine trace_limit sp hD hh.bounds_moll (tendsto_moll hc)
    (trace_moll sp hD hh hz) (hs.summable.norm.mul_left (Real.exp (1/2))) ?_
  intro n z
  by_cases hz : stripSigned m b z = 0
  · simp [term, hz]
  have hu := sp.signed_abs z hz
  rw [term, hh.laplace_moll n hu, mul_left_comm, norm_mul]
  exact mul_le_mul_of_nonneg_right (laplace_phi_bound n hu) (norm_nonneg _)

lemma identity (hh : TestBounds a C L 2 h) (hc : Continuous h)
    (hz : (∀ x, x ≤ 0 → h x = 0) ∨ D.HasStripSpectrum m b)
    (hs : Summable (fun z ↦ (stripSigned m b z : ℂ) * laplace h (z-1/2))) :
    D.TraceIdentity m b h :=
  ⟨hh.summable_primeTerm hD, hh.adjoint.summable_primeTerm hD,
    fun μ hm ↦ hh.archIntegrable (by norm_num) (hD.shifts_nonneg μ hm),
    fun μ hm ↦ hh.adjoint.archIntegrable (by norm_num) (hD.shifts_nonneg μ hm),
    fun _ ↦ hh.laplaceIntegrable,
    sp.trace_bounds hD hh hc hz hs.hasSum ▸ hs.hasSum⟩

end HasPositiveSpectrum
end OAI.NumberTheory.Langlands.EulerData

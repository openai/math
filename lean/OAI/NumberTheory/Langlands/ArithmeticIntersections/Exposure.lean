module

public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.RankedMoments
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Penalization at a strict level

The final argument of fixed:pairing. We use positive dilations followed by
a negative offset (the permitted test class need not include indicator scores
or upper clippings).
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped symmDiff

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Exposure

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

@[expose] public def test (x : Score L) (m r : ℝ) : Score L :=
  (x.scale (2*m/r)).addConst (-m)

@[expose] public def loss (x : Score L) (m r : ℝ) : ℝ :=
  2*m * gap (x.gt 0) (x.gt r)

public theorem loss_tendsto (x : Score L) (m : ℝ) :
    Tendsto (loss x m) (𝓝[>] 0) (𝓝 0) := by
  let := Ranked.metricSpace L
  simpa [gap] using! ((continuous_gap.tendsto (x.gt 0, x.gt 0)).comp
    (tendsto_const_nhds.prodMk_nhds (x.tendsto_gt_right 0))).const_mul (2*m)

private theorem bill {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {s} (hs : MeasurableSet s) (a : ℝ) :
    a * μ.real s = ∫ ω, s.indicator (fun _ => a) ω ∂μ := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_comm]

private theorem small {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) {t : ℝ} (ht : t ≤ 0) :
    2*m/r*t + -m ≤ -m :=
  add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht)

private theorem big {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) {t : ℝ} (ht : r < t) :
    m ≤ 2*m/r*t + -m := by
  have h : 2*m/r*r = 2*m := div_mul_cancel₀ _ hr.ne'
  linarith [mul_le_mul_of_nonneg_left ht.le (show 0 ≤ 2*m/r by positivity)]

private theorem mid {m r : ℝ} (hm : 0 ≤ m) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    -m ≤ 2*m/r*t + -m :=
  le_add_of_nonneg_left (by positivity)

section

variable {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {g : Grid Ω L} {x : Score L}
    {f : Ω → ℝ} {m r : ℝ} (h : g.Realizes x f) (hx : x.L1)
    (hm : 0 ≤ m) (hr : 0 < r)

include h hx hm hr

private theorem pin_aux {s : Set Ω} (hs : UpperEvent s) :
    (test x m r).pair (.ind (g.cut s)) + m * rdist (g.cut s) (x.gt 0) ≤
    (test x m r).pair (.ind (x.gt 0)) + loss x m r := by
  have hy := (h.scale (show 0 ≤ 2*m/r by positivity)).addConst (-m)
  have hyl := (hx.scale (2*m/r)).addConst (-m)
  have h0 := h.event_gt 0
  have h1 := h.event_gt r
  have hs' := g.realizes_ind hs
  have h0' := g.realizes_ind h0
  rw [loss, ← h.cut_gt, ← h.cut_gt, g.rdist_cut hs h0, g.gap_cut h0 h1,
    bill _ (hs.meas.symmDiff h0.meas), bill _ (h0.meas.diff h1.meas),
    test, hy.pair hs', hy.pair h0']
  have hsI := hy.integrable_mul_right hs' hyl (Score.bounded_ind _)
  have h0I := hy.integrable_mul_right h0' hyl (Score.bounded_ind _)
  have hrI := (integrable_const (μ := g.law) m).indicator (hs.meas.symmDiff h0.meas)
  have hgI := (integrable_const (μ := g.law) (2*m)).indicator (h0.meas.diff h1.meas)
  rw [← integral_add hsI hrI, ← integral_add h0I hgI]
  refine integral_mono (hsI.add hrI) (h0I.add hgI) ?_
  intro ω
  by_cases ht : 0 < f ω
  · by_cases hb : r < f ω
    · have := big hm hr hb
      by_cases hω : ω ∈ s <;>
        simp only [Set.indicator, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_ofPred, ht, hb, hω] <;> simp
      linarith only [this]
    · have := mid hm hr ht
      by_cases hω : ω ∈ s <;>
        simp only [Set.indicator, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_ofPred, ht, hb, hω] <;> simp <;> linarith only [this, hm]
  · have := small hm hr (not_lt.mp ht)
    by_cases hω : ω ∈ s <;>
        simp only [Set.indicator, Set.mem_symmDiff, Set.mem_sdiff, Set.mem_ofPred, ht, hω] <;> simp
    linarith only [this]

private theorem shadow_aux {z : Score L} {b : Ω → ℝ} (hb : g.Realizes z b)
    (hz : z.InRange (-m) m) :
    (z ⊔ test x m r).mean - (test x m r ⊔ 0).mean ≤
      z.mean - z.pair (.ind (x.gt 0)) + loss x m r := by
  have hy := (h.scale (show 0 ≤ 2*m/r by positivity)).addConst (-m)
  have hyl := (hx.scale (2*m/r)).addConst (-m)
  have h0 := h.event_gt 0
  have h1 := h.event_gt r
  have h0' := g.realizes_ind h0
  rw [loss, ← h.cut_gt, ← h.cut_gt, g.gap_cut h0 h1, bill _ (h0.meas.diff h1.meas),
      test, (hb.sup hy).mean, (hy.sup g.realizes_zero).mean, hb.mean, hb.pair h0']
  have hI := hy.integrable hyl
  have hzL := Score.L2.l1 (Score.Bounded.l2 ⟨-m,m,hz⟩)
  have hzI := hb.integrable hzL
  have hdI := hb.integrable_mul_right h0' hzL (Score.bounded_ind _)
  have hgI := (integrable_const (μ := g.law) (2*m)).indicator (h0.meas.diff h1.meas)
  have hbx := hzI.sup hI
  have hx0 := hI.sup (integrable_const (0 : ℝ))
  erw [← integral_sub hbx hx0, ← integral_sub hzI hdI, ← integral_add (hzI.sub hdI) hgI]
  refine integral_mono_ae (hbx.sub hx0) ((hzI.sub hdI).add hgI) ?_
  filter_upwards [(hb.inRange_iff _ _).mp hz] with ω ha
  rcases ha with ⟨ha,ha'⟩
  simp only [Pi.sub_apply, Pi.sup_apply, Set.indicator, Set.mem_sdiff,
    Set.mem_ofPred]
  by_cases ht : 0 < f ω
  · by_cases hu : r < f ω
    · have := big hm hr hu
      rw [sup_eq_right.mpr (ha'.trans this), sup_eq_left.mpr (hm.trans this)]
      simp [ht, hu]
    · let e := 2*m/r*f ω + -m
      have : b ω ⊔ e - (e ⊔ 0) ≤ 2*m := by
        rw [sub_le_iff_le_add, sup_le_iff]
        constructor
        · linarith only [ha', hm, show 0 ≤ e ⊔ 0 from le_sup_right]
        · linarith only [hm, show e ≤ e ⊔ 0 from le_sup_left]
      simpa [e, ht, hu] using this
  · have := small hm hr (not_lt.mp ht)
    rw [sup_eq_left.mpr (this.trans ha), sup_eq_right.mpr (this.trans (neg_nonpos.mpr hm))]
    simp [ht]

end

variable {m r : ℝ} {x : Score L}

public theorem pin (hx : x.L1) (hm : 0 ≤ m) (hr : 0 < r) (v : L) :
    (test x m r).pair (.ind v) + m * rdist v (x.gt 0) ≤
    (test x m r).pair (.ind (x.gt 0)) + loss x m r := by
  have h := x.realizes_snd (.ind v)
  have := pin_aux (x.realizes_fst (.ind v)) hx hm hr (h.event_gt 0)
  simpa [h.cut_gt, Score.gt_ind] using this

public theorem shadow (hx : x.L1) (hm : 0 ≤ m) (hr : 0 < r)
    {z : Score L} (hz : z.InRange (-m) m) :
    (z ⊔ test x m r).mean - (test x m r ⊔ 0).mean ≤
      z.mean - z.pair (.ind (x.gt 0)) + loss x m r :=
  shadow_aux (x.realizes_fst z) hx hm hr (x.realizes_snd z) hz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Exposure

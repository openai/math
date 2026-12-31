module

public import OAI.Analysis.Langlands.Age.Fade
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.JumpDefs
import OAI.Analysis.Langlands.Age.Along
import OAI.NumberTheory.Langlands.TimeGroup.LogTail.LogTailIntegral
import OAI.NumberTheory.Langlands.JumpBasic

/-!
# Using jump costs

Short-window jump costs, pole, and L² control the *whole* energy for
nonnegative signals. Longer jumps help. We exploit this, with the
log-tail property, to control compact profiles and prove continuity.
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace OAI.Analysis.Langlands.Age

open NumberTheory.Langlands
open TimeGroup ArithmeticIntersections

variable {G : Type} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Measure (TimeGroup G)}
  {E : (TimeGroup G → ℝ) → ℝ≥0∞}

theorem pole_sig (f : Age G) : poleCost f.sig = H f * V f := by
  have h z : f.sig z * Real.exp (-z.1.toAdd / 2) = f z := by
    rw [neg_div, Real.exp_neg, mul_comm]
    exact (f.apply_eq z).symm
  have g z : f.sig z * Real.exp (z.1.toAdd / 2) = u z * f z := by
    rw [mul_comm]
    exact f.rt_mul_sig z
  simp [poleCost, H_def, V_def, h, g]

theorem Compact.window {f : Age G} (hf : f.Compact) :
    ∃ T, Function.support f.sig ⊆ _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.window G T := by
  obtain ⟨T,h⟩ := hf
  refine ⟨T, fun z hz => ?_⟩
  by_contra hn
  apply hz
  rw [sig_apply, h z (fun e => hn (abs_le.mpr e)), mul_zero]

theorem Compact.span {f : Age G} (hf : f.Compact) :
    ∃ T, 1 ≤ T ∧ SpanLE f.sig T := by
  obtain ⟨T,h⟩ := hf.window
  exact ⟨max (T+T) 1,le_max_right ..,fun x hx y hy =>
    (spanLE_of_support h x hx y hy).trans (le_max_left ..)⟩

theorem Compact.isSignal_sig {f : Age G} (hf : f.Compact) : IsSignal f.sig where
  measurable := f.regular.measurable
  hasCompactSupport := by
    obtain ⟨T,h⟩ := hf.window
    exact (compact_window G T).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal h (compact_window G T).isClosed)
  bdd := by
    obtain ⟨C,-,h⟩ := f.regular.bounded
    exact ⟨C,h⟩

theorem corr_square_le {f : Age G} {C : ℝ} (h : ∀ z, |f.sig z| ≤ C) :
    corr f.sig f.sig 1 ≤ C * ∫ z, |f.sig z| ∂kappa G := by
  rw [corr_one, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    (f.regular.integrable.abs.const_mul _) (ae_of_all _ fun z => ?_)
  dsimp only
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (h z) (abs_nonneg _)

private theorem jump_peak {f : Age G} {C : ℝ} (h : ∀ z, |f.sig z| ≤ C) (z) :
    jump f.sig z ≤ (C+C) * f.changeRight z := by
  rw [changeRight, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    ((f.int_changeRight z).const_mul _) (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right ((abs_sub ..).trans (add_le_add (h _) (h x))) (abs_nonneg _)

private theorem jump_bound (ht : LogTail Ω)
    {f : ℕ → Age G} (hf : Steady f) (hc : ∀ i, (f i).Compact)
    {D : ℝ} (hd : ∀ i, corr (f i).sig (f i).sig 1 ≤ D) (T : ℝ) :
    ∃ b, IntegrableOn b (window G T) Ω ∧ ∀ i z, ‖jump (f i).sig z‖ ≤ b z := by
  let b z := ⨆ i, jump (f i).sig z
  have hs i := (hc i).isSignal_sig
  have mb : Measurable b := Measurable.iSup fun i => (continuous_jump (hs i)).measurable
  have mw := (compact_window G T).measurableSet
  have h i z : jump (f i).sig z ≤ 4 * D :=
    (jump_le (hs i) z).trans (by gcongr; exact hd i)
  have le i z : jump (f i).sig z ≤ b z :=
    le_ciSup ⟨_,forall_mem_range.mpr (fun i => h i z)⟩ i
  have nb z : 0 ≤ b z := (jump_nonneg ..).trans (le 0 z)
  have bd z : ‖(window G T).indicator b z‖ ≤ b z := by
    by_cases hz : z ∈ window G T
    · simp [hz, abs_of_nonneg (nb z)]
    · simpa [hz] using nb z
  refine ⟨b, (integrable_indicator_iff mw).mp ?_, fun i z => ?_⟩
  · obtain ⟨C,nc,hC⟩ := hf.peak
    obtain ⟨B,-,hB⟩ := uniform_changeRight f hf.modulus
    refine ht.integrable (T := T) (L := (C+C) * B)
      ((mb.indicator mw).aestronglyMeasurable)
      (fun z => (bd z).trans (ciSup_le fun i => h i z))
      (fun z hz => indicator_of_notMem (show z ∉ window G T from hz.not_ge) _) ?_
    intro r hr z hz
    rw [mul_assoc]
    exact (bd z).trans (ciSup_le fun i =>
      (jump_peak (hC i) z).trans (mul_le_mul_of_nonneg_left (hB i r hr.2 z hz) (by positivity)))
  · rw [Real.norm_of_nonneg (jump_nonneg _ _)]
    exact le i z


variable {f : Age G}

theorem Compact.jump_integrable (hf : f.Compact) (ht : LogTail Ω) (T : ℝ) :
    IntegrableOn (jump f.sig) (_root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.window G T) Ω := by
  obtain ⟨b,ib,h⟩ := jump_bound ht (steady_const f) (fun _ => hf) (fun _ => le_rfl) T
  exact Integrable.mono' ib (continuous_jump hf.isSignal_sig).aestronglyMeasurable
    (ae_of_all _ (h 0))

theorem Compact.finite_jump (hf : f.Compact) (ht : LogTail Ω)
    (hj : HasJumpFormula E Ω) : E f.sig ≠ ∞ :=
  (hj.finite_iff one_pos hf.isSignal_sig).mpr (hf.jump_integrable ht 1)

private theorem probe : ∃ g : Age G, g.Compact ∧ SpanLE g.sig 1 ∧ corr g.sig g.sig 1 = 1 := by
  let g : Age G := box 0 0 1
  have h : g.InPitch (Ioc 0 1) := box_inPitch _ _ _
  refine ⟨g, ⟨1,fun z hz => h z (fun e => hz ⟨by linarith [e.1],e.2⟩)⟩, ?_, ?_⟩
  · have b z (hz : z ∈ Function.support g.sig) : z.1.toAdd ∈ Ioc (0:ℝ) 1 := by
      by_contra hn
      exact hz (by rw [sig_apply, h z hn, mul_zero])
    intro x hx y hy
    obtain ⟨_,_⟩ := b x hx
    obtain ⟨_,_⟩ := b y hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have d z : g.sig z ^ 2 = (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) z.1.toAdd := by
      unfold g
      rw [sig_box]
      split
      · next h => rw [indicator_of_mem h]; simp
      · next h => rw [indicator_of_notMem h]; simp
    simp_rw [corr_one, d]
    rw [int_mp pitch_preserving (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable,
      integral_indicator measurableSet_Ioc]
    simp

private theorem shell_eq (ht : LogTail Ω) (hj : HasJumpFormula E Ω)
    {T : ℝ} (hT : 1 ≤ T) (hc : f.Compact) (hs : SpanLE f.sig T) :
    (E f.sig).toReal = poleCost f.sig + jumpCoeff T * corr f.sig f.sig 1 +
      ((∫ z in window G T \ window G 1, jump f.sig z ∂Ω) +
        ∫ z in window G 1, jump f.sig z ∂Ω) / 4 := by
  rw [hj.eq (one_pos.trans_le hT) hc.isSignal_sig hs (hc.finite_jump ht hj),
    corr_one, setIntegral_sdiff (compact_window G 1).measurableSet
      (hc.jump_integrable ht T) (window_mono G hT)]
  ring


/-- Global energy upper bound by the unit jump window. -/
theorem unit_jump (ht : LogTail Ω) (hj : HasJumpFormula E Ω)
    (hc : f.Compact) (hf : 0 ≤ f) :
    (E f.sig).toReal ≤ H f * V f + jumpCoeff 1 * corr f.sig f.sig 1 +
      (∫ z in window G 1, jump f.sig z ∂Ω) / 4 := by
  obtain ⟨T,hT,s⟩ := hc.span
  let U := window G T \ window G 1
  obtain ⟨g,c,r,m⟩ := probe (G := G)
  have d : (∫ z in U, jump g.sig z ∂Ω) = 4 * (jumpCoeff 1 - jumpCoeff T) := by
    have h := shell_eq ht hj hT c (fun x hx y hy => (r x hx y hy).trans hT)
    rw [hj.eq one_pos c.isSignal_sig r (c.finite_jump ht hj), ← corr_one, m] at h
    unfold U
    linarith only [h]
  have l : (∫ z in U, jump f.sig z ∂Ω) ≤ corr f.sig f.sig 1 * (4 * (jumpCoeff 1 - jumpCoeff T)) := by
    rw [← d, ← integral_const_mul]
    refine setIntegral_mono_on ((hc.jump_integrable ht T).mono_set sdiff_subset)
      (Integrable.const_mul ((c.jump_integrable ht T).mono_set sdiff_subset) _)
      ((compact_window G _).measurableSet.diff (compact_window G _).measurableSet) ?_
    intro z hz
    have e : corr g.sig g.sig z = 0 :=
      not_not.mp fun h => hz.2 (r.corr_support h)
    rw [jump_eq c.isSignal_sig, m, e, jump_eq hc.isSignal_sig]
    have h : 0 ≤ corr f.sig f.sig z :=
      integral_nonneg fun x => mul_nonneg (sig_nonneg.mpr hf x) (sig_nonneg.mpr hf _)
    linarith only [h]
  rw [shell_eq ht hj hT hc s, pole_sig]
  unfold U at l
  linarith only [l]

theorem Fades.energy_compact_nonneg {f : ℕ → Age G} (h : Fades f)
    (hc : ∀ i, (f i).Compact) (hf : ∀ i, 0 ≤ f i)
    (ht : LogTail Ω) (hj : HasJumpFormula E Ω) :
    Tendsto (fun i => E (f i).sig) atTop (𝓝 0) := by
  have c : Tendsto (fun i => corr (f i).sig (f i).sig 1) atTop (𝓝 0) := by
    obtain ⟨C,-,hC⟩ := h.toSteady.peak
    exact squeeze_zero (fun _ => corr_one_nonneg _) (fun i => corr_square_le (hC i))
      (by simpa using h.tendsto_sig.const_mul C)
  have t : Tendsto (fun i => ∫ z in window G 1, jump (f i).sig z ∂Ω) atTop (𝓝 0) := by
    obtain ⟨D,hD⟩ := c.bddAbove_range
    obtain ⟨b,ib,hb⟩ := jump_bound ht h.toSteady hc (fun i => hD (mem_range_self i)) 1
    rw [← integral_zero (G := ℝ) (μ := Ω.restrict (window G 1))]
    refine tendsto_integral_of_dominated_convergence b
      (fun i => (continuous_jump (hc i).isSignal_sig).aestronglyMeasurable)
      ib (fun i => ae_of_all _ (hb i)) (ae_of_all _ fun z => ?_)
    exact squeeze_zero (fun _ => jump_nonneg _ _) (fun i => jump_le (hc i).isSignal_sig z)
      (by simpa using c.const_mul 4)
  have e : Tendsto (fun i => (E (f i).sig).toReal) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => ENNReal.toReal_nonneg)
      (fun i => unit_jump ht hj (hc i) (hf i)) ?_
    simpa [abs_of_nonneg (hf _)] using
      ((h.tendsto_H.mul h.tendsto_V).add (c.const_mul (jumpCoeff 1))).add (t.div_const 4)
  simpa [ENNReal.ofReal_toReal ((hc _).finite_jump ht hj)] using ENNReal.tendsto_ofReal e

end OAI.Analysis.Langlands.Age

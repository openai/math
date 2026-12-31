module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OAI.Analysis.Langlands.WeakMean

/-!
# ENN-valued weak limits

Clip the inputs uniformly, take their weak-star ultralimit, and pass
up to the supremum over clipping levels. The result is additive (a.e.)
even on unbounded inputs. This device lets us extract pointwise gaps
that still have measurable secants.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Filter MeasureTheory Topology
open scoped ENNReal

namespace WeakENN

open Analysis.Langlands

variable {Ω I : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ] (U : Ultrafilter I)
local notation "L" => (U : Filter I)
variable (F G : I → Ω → ℝ≥0∞)

private def clip (n : ℕ) : I → Ω → ℝ :=
  fun i z => (min (n : ℝ≥0∞) (F i z)).toReal

omit [IsFiniteMeasure μ] in
private lemma clip_bdd (n) : WeakMean.Bdd U μ (clip F n) :=
  ⟨n,.of_forall fun _ => .of_forall fun _ => by
    rw [clip, abs_of_nonneg ENNReal.toReal_nonneg, ← ENNReal.toReal_natCast]
    exact ENNReal.toReal_mono (by simp) (min_le_left ..)⟩

local notation "W" => weakMean U (fun _ => Bill.chosen μ)
private def level (n : ℕ) (z : Ω) := ENNReal.ofReal (W (clip F n) z)

/-- ENN weak mean. -/
def lim (z : Ω) : ℝ≥0∞ := ⨆ n, level μ U F n z

private lemma level_meas (n) : Measurable (level μ U F n) :=
  (WeakMean.measurable ..).ennreal_ofReal

lemma measurable : Measurable (lim μ U F) :=
  Measurable.iSup (level_meas μ U F)

private lemma level_le (n) (z : Ω) : level μ U F n z ≤ lim μ U F z :=
  le_iSup (fun k => level μ U F k z) n

private lemma nonneg (n) : ∀ᵐ z ∂μ, 0 ≤ W (clip F n) z :=
  WeakMean.nonneg _ (clip_bdd ..) (.of_forall fun _ => .of_forall fun _ => ENNReal.toReal_nonneg)

private lemma level_mono {n m} (h : n ≤ m) :
    ∀ᵐ z ∂μ, level μ U F n z ≤ level μ U F m z := by
  suffices W (clip F n) ≤ᵐ[μ] W (clip F m) from this.mono (fun _ => ENNReal.ofReal_le_ofReal)
  refine WeakMean.mono _ (clip_bdd ..) (clip_bdd ..)
    (.of_forall fun _ => .of_forall fun _ => ?_)
  exact ENNReal.toReal_mono (by simp) (min_le_min_right _ (Nat.cast_le.mpr h))

private lemma mincut (c x y : ℝ≥0∞) : min c (x+y) ≤ min c x + min c y := by
  cases le_total c x with
  | inl h => rw [min_eq_left h]; exact (min_le_left ..).trans le_self_add
  | inr h =>
    cases le_total c y with
    | inl g => rw [min_eq_left g]; exact (min_le_left ..).trans le_add_self
    | inr g => rw [min_eq_right h, min_eq_right g]; exact min_le_right ..

private lemma level_subadd (n) :
    ∀ᵐ z ∂μ, level μ U (F+G) n z ≤ level μ U F n z + level μ U G n z := by
  have h : W (clip (F+G) n) ≤ᵐ[μ] W (clip F n) + W (clip G n) := by
    rw [← map_add]
    refine WeakMean.mono _ (clip_bdd ..) ((clip_bdd ..).add (clip_bdd ..))
      (.of_forall fun _ => .of_forall fun _ => ?_)
    simp only [clip, Pi.add_apply]
    rw [← ENNReal.toReal_add (by simp) (by simp)]
    exact ENNReal.toReal_mono (by simp) (mincut ..)
  exact h.mono (fun _ h => (ENNReal.ofReal_le_ofReal h).trans ENNReal.ofReal_add_le)

private lemma level_add_le (n m) :
    ∀ᵐ z ∂μ, level μ U F n z + level μ U G m z ≤ level μ U (F+G) (n+m) z := by
  have h : W (clip F n) + W (clip G m) ≤ᵐ[μ] W (clip (F+G) (n+m)) := by
    rw [← map_add]
    refine WeakMean.mono _ ((clip_bdd ..).add (clip_bdd ..)) (clip_bdd ..)
      (.of_forall fun _ => .of_forall fun _ => ?_)
    simp only [clip, Pi.add_apply]
    rw [← ENNReal.toReal_add (by simp) (by simp)]
    apply ENNReal.toReal_mono (by simp)
    rw [Nat.cast_add]
    exact le_min (add_le_add (min_le_left ..) (min_le_left ..))
      (add_le_add (min_le_right ..) (min_le_right ..))
  filter_upwards [nonneg μ U F n, nonneg μ U G m, h] with z hF hG h
  rw [level, level, ← ENNReal.ofReal_add hF hG]
  exact ENNReal.ofReal_le_ofReal h

lemma add :
    ∀ᵐ z ∂μ, lim μ U (F+G) z = lim μ U F z + lim μ U G z := by
  filter_upwards [ae_all_iff.mpr (level_subadd μ U F G), ae_all_iff.mpr fun n =>
    ae_all_iff.mpr (level_add_le μ U F G n)] with z h k
  refine le_antisymm (iSup_le fun n => (h n).trans
    (add_le_add (level_le ..) (level_le ..))) ?_
  rw [lim, lim, ENNReal.iSup_add]
  refine iSup_le fun n => ?_
  rw [ENNReal.add_iSup]
  exact iSup_le fun m => (k n m).trans (level_le ..)

omit [IsFiniteMeasure μ] in
private lemma mult {f : Ω → ℝ≥0∞} (hf : Measurable f) (n : ℕ) {t}
    (ht : Integrable t μ) :
    Integrable ((fun z => (min (n : ℝ≥0∞) (f z)).toReal) * t) μ := by
  refine (ht.norm.const_mul (n : ℝ)).mono'
    ((measurable_const.min hf).ennreal_toReal.aestronglyMeasurable.mul ht.1)
    (.of_forall fun _ => ?_)
  rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← ENNReal.toReal_natCast]
  exact ENNReal.toReal_mono (by simp) (min_le_left ..)

lemma const {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    lim μ U (fun _ => f) =ᵐ[μ] f := by
  have h (n) : W (clip (fun _ => f) n) =ᵐ[μ]
      fun z => (min (n : ℝ≥0∞) (f z)).toReal :=
    (WeakMean.weak _ (clip_bdd ..)).congr
      (WeakMean.weak_const (fun _ => mult μ hf n)) (.of_forall fun _ => .rfl)
  filter_upwards [ae_all_iff.mpr h] with z hz
  symm
  calc
    _ = ⨆ n : ℕ, (n : ℝ≥0∞) ⊓ f z := by rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]
    _ = _ := iSup_congr (fun n => by rw [level, hz n, ENNReal.ofReal_toReal (by simp)])

lemma mono (h : ∀ᶠ i in L, F i ≤ᵐ[μ] G i) :
    lim μ U F ≤ᵐ[μ] lim μ U G := by
  have hn (n) : W (clip F n) ≤ᵐ[μ] W (clip G n) :=
    WeakMean.mono _ (clip_bdd ..) (clip_bdd ..)
      (h.mono fun _ h => h.mono fun _ h => ENNReal.toReal_mono (by simp) (min_le_min le_rfl h))
  filter_upwards [ae_all_iff.mpr hn] with z hz
  exact iSup_mono (fun n => ENNReal.ofReal_le_ofReal (hz n))

lemma lintegral_le (hm : ∀ i, Measurable (F i)) {c}
    (h : ∀ i, ∫⁻ z, F i z ∂μ ≤ c) :
    ∫⁻ z, lim μ U F z ∂μ ≤ c := by
  unfold lim
  have hl : ∀ᵐ z ∂μ, Monotone (fun n => level μ U F n z) := by
    filter_upwards [ae_all_iff.mpr (fun n : ℕ => level_mono μ U F (Nat.le_succ n))] with z hz
    exact monotone_nat_of_le_succ hz
  rw [lintegral_iSup' (fun _ => (level_meas ..).aemeasurable) hl]
  refine iSup_le fun n => ?_
  have p := WeakMean.weak (fun _ => Bill.chosen μ) (clip_bdd μ U F n)
  have h1 : Integrable (1 : Ω → ℝ) μ := integrable_const _
  have hw : Integrable (W (clip F n)) μ := by simpa using p.integrable h1
  have hi (i) : Integrable (clip F n i) μ := by unfold clip; simpa using mult μ (hm i) n h1
  have hU : Tendsto (fun i => ∫ z, clip F n i z ∂μ) L (𝓝 (∫ z, W (clip F n) z ∂μ)) := by
    simpa using p.tendsto_integral h1 (.of_forall fun i => mult μ (hm i) n h1)
  unfold level
  rw [← ofReal_integral_eq_lintegral_ofReal hw (nonneg ..)]
  refine le_of_tendsto' (ENNReal.tendsto_ofReal hU) (fun i => ?_)
  rw [ofReal_integral_eq_lintegral_ofReal (hi i) (.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact (lintegral_mono fun _ => ENNReal.ofReal_toReal_le.trans (min_le_right ..)).trans (h i)


lemma le {s : Set Ω} (hs : MeasurableSet s) (b)
    (h : ∀ᶠ i in L, ∀ᵐ z ∂μ, z ∈ s → F i z ≤ b) :
    ∀ᵐ z ∂μ, z ∈ s → lim μ U F z ≤ b := by
  classical
  let g : Ω → ℝ≥0∞ := s.piecewise (fun _ => b) (fun _ => ⊤)
  have hm : Measurable g := .piecewise hs measurable_const measurable_const
  have hle : ∀ᶠ i in L, F i ≤ᵐ[μ] g := h.mono fun _ hi => hi.mono fun z hz => by
    by_cases a : z ∈ s
    · simpa [g,a] using hz a
    · simp [g,a]
  filter_upwards [(mono μ U _ _ hle).trans (const μ U hm).le] with z hz a
  simpa [g,a] using hz

lemma ge {s : Set Ω} (hs : MeasurableSet s) (b)
    (h : ∀ᶠ i in L, ∀ᵐ z ∂μ, z ∈ s → b ≤ F i z) :
    ∀ᵐ z ∂μ, z ∈ s → b ≤ lim μ U F z := by
  classical
  let g : Ω → ℝ≥0∞ := s.piecewise (fun _ => b) (fun _ => 0)
  have hm : Measurable g := .piecewise hs measurable_const measurable_const
  have hle : ∀ᶠ i in L, g ≤ᵐ[μ] F i := h.mono fun _ hi => hi.mono fun z hz => by
    by_cases a : z ∈ s
    · simpa [g,a] using hz a
    · simp [g,a]
  filter_upwards [(const μ U hm).ge.trans (mono μ U _ _ hle)] with z hz a
  simpa [g,a] using hz

lemma capture (f : Ω → ℝ≥0∞) (hf : Measurable f)
    (h : ∀ b : ℝ≥0∞, ∀ᶠ i in L, ∀ᵐ z ∂μ,
      (f z ≤ b → F i z ≤ b) ∧ (b < f z → b ≤ F i z)) :
    lim μ U F =ᵐ[μ] f := by
  have lo (b) : ∀ᵐ z ∂μ, f z ≤ b → lim μ U F z ≤ b :=
    le μ U F (measurableSet_le hf measurable_const) b
      ((h b).mono fun _ hi => hi.mono fun _ => And.left)
  have hi (b) : ∀ᵐ z ∂μ, b < f z → b ≤ lim μ U F z :=
    ge μ U F (measurableSet_lt measurable_const hf) b
      ((h b).mono fun _ hi => hi.mono fun _ => And.right)
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0∞
  filter_upwards [ae_all_iff.mpr fun n => (lo (u n)).and (hi (u n))] with z hz
  apply le_antisymm
  · by_contra! h
    obtain ⟨n,h₁,h₂⟩ := hu.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr h)
    exact h₂.not_ge ((hz n).1 h₁.le)
  · by_contra! h
    obtain ⟨n,h₁,h₂⟩ := hu.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr h)
    exact h₁.not_ge ((hz n).2 h₂)

end WeakENN
end OAI.NumberTheory.Langlands.BlochKato.Transverse

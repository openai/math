module

public import OAI.NumberTheory.Langlands.HaarDefs

/-!
# Existence of quotient Haar measures for closed embeddings

We construct by an everywhere-positive cutoff density. In particular our canonical choice on the
total space is in the same measure class as Haar measure.
-/

public section

namespace OAI.MeasureTheory.Langlands

open NumberTheory.Langlands

open _root_.MeasureTheory MeasureTheory.Measure Topology TopologicalSpace
open scoped ENNReal Pointwise

variable {G H : Type*} [Group G] [Group H] [MeasurableSpace G] [MeasurableSpace H]
  [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [BorelSpace G]
  [TopologicalSpace H] {i : H →* G}

private lemma tsum_bound (m : ℕ) {f : ℕ → ℝ≥0∞} (h : ∀ n, f n < ⊤)
    (hle : ∀ n, m ≤ n → f n ≤ 2⁻¹ ^ n) : ∑' n, f n < ⊤ := by
  let g n := if n < m then f n else 0
  calc
    ∑' n, f n ≤ ∑' n, (g n + 2⁻¹ ^ n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      dsimp [g]
      split
      · exact le_self_add
      · exact (hle _ (by omega)).trans le_add_self
    _ < ⊤ := by
      rw [ENNReal.tsum_add, tsum_eq_sum (s := Finset.range m)]
      · exact ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr (fun a ha ↦ by
          simp [g, Finset.mem_range.mp ha, h]), by simp⟩
      · exact fun b hb ↦ ite_eq_right (fun h ↦ hb (Finset.mem_range.mpr h))

omit [Group H] in
/-- Construct a strictly positive weight summable along every fiber. -/
lemma exists_fiber_weight [BorelSpace H]
    {j : H → G} (hj : IsClosedEmbedding j) (dh : Measure H)
    [IsLocallyFiniteMeasure dh] [NeZero dh] :
    ∃ B : G → ℝ≥0∞, Measurable B ∧ (∀ g, B g ≠ 0) ∧ (∀ g, B g ≠ ⊤) ∧
      (∀ g, (∫⁻ h, B (j h * g) ∂dh) ≠ 0) ∧
      (∀ g, (∫⁻ h, B (j h * g) ∂dh) ≠ ⊤) := by
  let K := CompactExhaustion.choice G
  let a n : ℝ≥0∞ := 1 + dh (j ⁻¹' (K n * (K n)⁻¹))
  have ha n : 1 ≤ a n := le_self_add
  have ha₀ n : a n ≠ 0 := (one_pos.trans_le (ha n)).ne'
  have ha' n : a n ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨by simp, (hj.isCompact_preimage
      ((K.isCompact n).mul (K.isCompact n).inv)).measure_ne_top⟩
  let w n := (2⁻¹ : ℝ≥0∞) ^ n * (a n)⁻¹
  have hw₀ n : 0 < w n :=
    pos_iff_ne_zero.mpr (mul_ne_zero (by simp) (ENNReal.inv_pos.mpr (ha' n)).ne')
  have hw n : w n ≤ 2⁻¹ ^ n :=
    mul_le_of_le_one_right bot_le (ENNReal.inv_le_one.mpr (ha n))
  let b n := (K n).indicator (fun _ ↦ w n)
  have hb n : Measurable (b n) := measurable_const.indicator (K.isCompact n).measurableSet
  let B g := ∑' n, b n g
  have hB : Measurable B := Measurable.tsum hb
  have hB₀ g : B g ≠ 0 := by
    obtain ⟨n, hn⟩ := K.exists_mem g
    exact ne_of_gt (lt_of_lt_of_le (by simpa [b, hn] using hw₀ n)
      (ENNReal.le_tsum (f := (b · g)) n))
  refine ⟨B, hB, hB₀, ?_, ?_, ?_⟩
  · intro g
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n ↦ 2⁻¹ ^ n) ?_)
      (by simp))
    exact fun n ↦ (Set.indicator_le_self _ _ g).trans (hw n)
  · intro g
    rw [← pos_iff_ne_zero, lintegral_pos_iff_support (f := fun h ↦ B (j h * g)) (hB.comp
      (hj.continuous.measurable.mul_const g)), Function.support_eq_univ (fun h ↦ hB₀ (j h * g))]
    simp [NeZero.ne dh]
  · intro g
    let t h := j h * g
    have ht : IsClosedEmbedding t := (Homeomorph.mulRight g).isClosedEmbedding.comp hj
    obtain ⟨m, hm⟩ := K.exists_mem g
    have int n : (∫⁻ h, b n (t h) ∂dh) = w n * dh (t ⁻¹' (K n)) := by
      change (∫⁻ h, (t ⁻¹' (K n)).indicator (fun _ ↦ w n) h ∂dh) = _
      rw [lintegral_indicator (ht.continuous.measurable (K.isCompact n).measurableSet)]
      simp
    refine ne_of_lt ?_
    unfold B
    rw [lintegral_tsum (f := fun n h ↦ b n (t h))
      (fun n ↦ ((hb n).comp ht.continuous.measurable).aemeasurable)]
    simp_rw [int]
    refine tsum_bound m ?_ ?_
    · exact fun n ↦ ENNReal.mul_lt_top ((hw n).trans_lt (by finiteness))
        (ht.isCompact_preimage (K.isCompact n)).measure_lt_top
    · intro n hn
      have hle : dh (t ⁻¹' K n) ≤ a n := by
        refine le_trans (measure_mono (fun h hh ↦ ?_)) le_add_self
        exact ⟨_, hh, _, Set.inv_mem_inv.mpr (K.subset (by omega) hm), mul_inv_cancel_right ..⟩
      refine (mul_le_mul_right hle _).trans ?_
      unfold w
      rw [mul_assoc, ENNReal.inv_mul_cancel (ha₀ _) (ha' _), mul_one]

variable [IsTopologicalGroup H] [SecondCountableTopology H] [BorelSpace H]
variable [LocallyCompactSpace H]

lemma exists_cutoff (hi : IsClosedEmbedding i) (dh : Measure H) [IsHaarMeasure dh] :
    ∃ c : G → ℝ≥0∞, Measurable c ∧ (∀ g, c g ≠ 0) ∧ (∀ g, c g ≠ ⊤) ∧
      (∀ g, ∫⁻ h, c ((i h)⁻¹ * g) ∂dh = 1) := by
  have hj : IsClosedEmbedding (fun h ↦ (i h)⁻¹) :=
    (Homeomorph.inv G).isClosedEmbedding.comp hi
  obtain ⟨B, hB, hB₀, hB', ha₀, ha'⟩ := exists_fiber_weight hj dh
  let a g := ∫⁻ h, B ((i h)⁻¹ * g) ∂dh
  have ha : Measurable a :=
    Measurable.lintegral_prod_right (hB.comp ((hj.continuous.measurable.comp
      measurable_snd).mul measurable_fst))
  have ainv h g : a ((i h)⁻¹ * g) = a g := by
    simpa [a, mul_assoc] using
      lintegral_mul_left_eq_self (μ := dh) (fun x ↦ B ((i x)⁻¹ * g)) h
  refine ⟨fun g ↦ B g * (a g)⁻¹, hB.mul ha.inv,
    fun g ↦ mul_ne_zero (hB₀ g) (by simpa using ha' g),
    fun g ↦ ENNReal.mul_ne_top (hB' g) (by simpa using ha₀ g), ?_⟩
  intro g
  simp_rw [ainv]
  rw [lintegral_mul_const]
  · exact ENNReal.mul_inv_cancel (ha₀ g) (ha' g)
  · exact hB.comp (hj.continuous.measurable.mul_const g)

theorem qHaar_spec (hi : IsClosedEmbedding i) (dh : Measure H) (dg : Measure G)
    [IsHaarMeasure dh] [IsHaarMeasure dg] : QHaarSpec i dh dg (qHaar i dh dg) := by
  suffices h : ∃ ν, QHaarSpec i dh dg ν by
    rw [qHaar, dite_eq_left h]
    exact h.choose_spec
  obtain ⟨c, hc, hc₀, hc', hc₁⟩ := exists_cutoff hi dh
  refine ⟨dg.withDensity c, ⟨?_⟩, SigmaFinite.withDensity_of_ne_top' hc',
    withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' hc.aemeasurable (ae_of_all _ hc₀)⟩
  intro f hf
  have im := hi.continuous.measurable
  have hν : SigmaFinite (dg.withDensity c) := SigmaFinite.withDensity_of_ne_top' hc'
  symm
  rw [lintegral_lintegral_swap]
  · calc
      _ = ∫⁻ h, ∫⁻ g, c ((i h)⁻¹ * g) * f g ∂dg ∂dh := by
        apply lintegral_congr
        intro h
        rw [lintegral_withDensity_eq_lintegral_mul _ hc,
          ← lintegral_mul_left_eq_self _ (i h)⁻¹]
        · simp
        · exact hf.comp (measurable_const.mul measurable_id')
      _ = ∫⁻ g, f g ∂dg := by
        rw [lintegral_lintegral_swap]
        · apply lintegral_congr
          intro g
          rw [lintegral_mul_const, hc₁, one_mul]
          exact hc.comp (im.inv.mul_const g)
        · exact ((hc.comp ((im.inv.comp measurable_fst).mul measurable_snd)).mul
            (hf.comp measurable_snd)).aemeasurable
  · exact (hf.comp ((im.comp measurable_snd).mul measurable_fst)).aemeasurable

theorem isQHaar_qHaar (hi : IsClosedEmbedding i) (dh : Measure H) (dg : Measure G)
    [IsHaarMeasure dh] [IsHaarMeasure dg] : IsQHaar i dh dg (qHaar i dh dg) :=
  (qHaar_spec hi dh dg).1

theorem ae_qHaar (hi : IsClosedEmbedding i) (dh : Measure H) (dg : Measure G)
    [IsHaarMeasure dh] [IsHaarMeasure dg] : ae (qHaar i dh dg) = ae dg :=
  le_antisymm (qHaar_spec hi dh dg).2.2.1.ae_le (qHaar_spec hi dh dg).2.2.2.ae_le

end OAI.MeasureTheory.Langlands

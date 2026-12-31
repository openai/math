module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Cut
public import OAI.ArithmeticGeometry.Langlands.Viaduct.Mosaic.Law
public import OAI.Probability.Langlands.GridSpectrum.Representation
import OAI.ArithmeticGeometry.Langlands.Viaduct.Coda.Frames

/-!
# Spectral frames

The representation needs
determinism (`deterministic_bit`), which we can get from
positive-formula recovery. With this representation `edge_cut` applies.
-/

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

open NumberTheory.Langlands

open Mosaic

open _root_.MeasureTheory Set ProbabilityTheory Probability.Langlands.GridSpectrum

section
open Filter
open scoped symmDiff ENNReal

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {t : ℝ} {r : Word → ℝ}

private lemma see_in_ctx (i j : ℕ) (t : ℝ) (p : Word)
    (h : (pos i, pos j) ∉ p.inks) :
    MeasurableSet[obs (ctx i j)] ((threshold t ∘ skip i j) ⁻¹' p.eval light) := by
  let := obs (ctx i j)
  induction p with
  | var k =>
    have e : (threshold t ∘ skip i j) ⁻¹' light k =
        {s | t ≤ skip i j s k.1 k.2} := by ext; simp [light, threshold]
    simp only [Grid.Expr.eval, e]
    refine measurableSet_le measurable_const (skip_cell _ _ _ _ ?_)
    intro e
    exact h (by simp [← e.1, ← e.2])
  | top => exact MeasurableSet.univ
  | bot => exact MeasurableSet.empty
  | inf p q hp hq =>
    simp at h; exact (hp h.1).inter (hq h.2)
  | sup p q hp hq =>
    simp at h; exact (hp h.1).union (hq h.2)

private lemma ctx_event (he : Exchangeable μ) (h : ArrayLaw r (μ.map (threshold t))) (i j : ℕ) :
    ∃ S : Set Ctx, MeasurableSet S ∧ ∀ᵐ s ∂μ, t ≤ entry i j s ↔ ctx i j s ∈ S := by
  let φ := threshold t ∘ skip i j
  have ht : MeasurePreserving (threshold t) μ (μ.map (threshold t)) :=
    ⟨measurable_threshold _, rfl⟩
  have hp : MeasurePreserving φ μ (μ.map (threshold t)) := ht.comp (he.skip_contract i j).mp
  let e := (pos i, pos j)
  obtain ⟨δ, hδ, hδ'⟩ := ENNReal.exists_pos_sum_of_countable ENNReal.top_ne_zero ℕ
  choose p hno harr using fun n ↦ h.recover e true (δ n) (NNReal.coe_pos.mpr (hδ n))
  let B n := p n |>.eval light
  let A := blink e true
  have hf : (∑' n, μ (φ ⁻¹' (B n ∆ A))) ≠ ∞ := by
    refine ne_top_of_le_ne_top hδ'.ne (ENNReal.tsum_le_tsum fun n ↦ ?_)
    rw [hp.measure_preimage ((word_clopen (p n)).1.measurableSet.symmDiff
      (blink_clopen e true).1.measurableSet).nullMeasurableSet]
    let := h.prob
    rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact (harr n).le
  have hm : MeasurableSet[obs (ctx i j)] (⋃ n, ⋂ l ≥ n, φ ⁻¹' B l) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun _ ↦
      see_in_ctx _ _ _ (p l) (hno _)
  obtain ⟨S, ms, hS⟩ := hm
  refine ⟨S, ms, ?_⟩
  filter_upwards [ae_eventually_notMem hf] with s hs
  have e' : φ s ∈ A ↔ t ≤ entry i j s := by
    simp [φ, A, e, light, threshold, skip, reindex, fold_self, entry]
  rw [← mem_preimage, ← e', hS, mem_iUnion]
  simp only [mem_iInter, mem_preimage, ← eventually_atTop]
  rw [← eventually_const (f := (atTop : Filter ℕ)) (p := φ s ∈ A)]
  exact eventually_congr (hs.mono fun n hn ↦ by
    change φ s ∉ B n ∆ A at hn
    rw [Set.mem_symmDiff] at hn
    tauto)

private lemma deterministic (he : Exchangeable μ) (h : ArrayLaw r (μ.map (threshold t))) :
    ∃ b : Ctx → Bool, Measurable b ∧ ∀ᵐ s ∂μ,
      threshold t (sample s) = fun i j ↦ b (ctx i j s) := by
  classical
  obtain ⟨S, ms, hS⟩ := ctx_event he h 0 0
  refine ⟨fun c ↦ if c ∈ S then true else false, measurable_const.ite ms measurable_const, ?_⟩
  simp only [funext_iff, ae_all_iff]
  intro i j
  filter_upwards [(he.move_mp (Equiv.swap 0 i).toEmbedding
    (Equiv.swap 0 j).toEmbedding).quasiMeasurePreserving.ae hS] with s hs
  simp only [move_entry, move_ctx, Equiv.coe_toEmbedding, Equiv.swap_apply_left] at hs
  change decide (t ≤ entry i j s) = _
  simp [hs]

private lemma represented (he : Exchangeable μ) (hd : Dissociated μ)
    (h : ArrayLaw r (μ.map (threshold t))) :
    ∃ g : Rep, g.law = μ.map (threshold t) := by
  exact representation_of_bit he hd (deterministic he h)

end

section
private def embed : Pattern → Ω :=
  fun s i j ↦ if s i j then 1 else 0

private lemma me : Measurable embed := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  exact measurable_const.ite (light_clopen (i, j)).1.measurableSet measurable_const

variable {ν : Measure Pattern} {r : Word → ℝ}

public lemma gridRep (h : ArrayLaw r ν) : ∃ g : Rep, g.law = ν := by
  let := h.prob
  let := (Measure.isProbabilityMeasure_map_iff (me.aemeasurable (μ := ν))).mpr inferInstance
  have e : (ν.map embed).map (threshold 1) = ν := by
    have eq : threshold 1 ∘ embed = id := by
      ext x i j
      cases h : x i j <;> simp [threshold, embed, h]
    rw [Measure.map_map (measurable_threshold _) me, eq, Measure.map_id]
  rw [← e]
  apply represented (r := r)
  · intro i j
    rw [Measure.map_map (measurable_reindex _ _) me]
    change ν.map (embed ∘ Mosaic.read i j) = _
    rw [← Measure.map_map me (continuous_read i j).measurable,
      (h.exchange i j i.injective j.injective).map_eq]
  · intro i u j v hi hj
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have mx := measurable_reindex i j hs
    have my := measurable_reindex u v ht
    rw [Measure.map_apply me (mx.inter my), Measure.map_apply me mx, Measure.map_apply me my]
    refine (h.dissociation i j u v i.injective j.injective u.injective v.injective hi hj _ _
      (me hs) (me ht)).trans (congrArg₂ (· * ·)
        ((h.exchange i j i.injective j.injective).measure_preimage (me hs).nullMeasurableSet).symm
        ((h.exchange u v u.injective v.injective).measure_preimage (me ht).nullMeasurableSet).symm)
  · rwa [e]

public theorem spectral (h : ArrayLaw r ν) : TurnCut ν → EdgeCut ν := by
  obtain ⟨g, rfl⟩ := gridRep h
  exact fun cut => edge_cut cut

end
end OAI.ArithmeticGeometry.Langlands.Viaduct.Coda

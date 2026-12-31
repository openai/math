module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.Bose.Calls
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Identification of projected measure away from zero from calls -/

noncomputable section
namespace OAI.NumberTheory.Langlands.Bose

open MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private def quo (c h x : ℝ) := (max (x-c) 0 - max (x-(c+h)) 0) / h

private theorem bound {c h : ℝ} (hc : 0 < c) (hh : 0 < h) (x : ℝ) :
    ‖quo c h x‖ ≤ (2/c) * max (x-c/2) 0 := by
  unfold quo
  rcases le_or_gt x c with hx|hx
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), sub_self, zero_div, norm_zero]
    positivity
  rw [max_eq_left (by linarith), max_eq_left (show 0 ≤ x-c/2 by linarith)]
  calc
    _ ≤ (1:ℝ) := by
      rw [norm_div, Real.norm_of_nonneg hh.le, div_le_iff₀ hh, Real.norm_eq_abs, abs_le]
      grind
    _ ≤ _ := by rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

private theorem quo_lim (c x : ℝ) :
    Tendsto (fun h => quo c h x) (𝓝[>] 0) (𝓝 ((Ioi c).indicator (fun _ => 1) x)) := by
  refine tendsto_const_nhds.congr' ?_
  unfold quo
  rcases le_or_gt x c with hx|hx
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have := mem_Ioi.mp hh
    rw [indicator_of_notMem (by simpa), max_eq_right (by linarith), max_eq_right (by linarith),
      sub_self, zero_div]
  · filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hx)] with h hh
    obtain ⟨hh, hx'⟩ := hh
    rw [indicator_of_mem (by simpa), max_eq_left (by linarith), max_eq_left (by linarith),
      eq_div_iff hh.ne']
    ring

@[expose] public def hingeImage (μ : Measure E) (v : E) := mapOrZero (fun z => ⟪v, z⟫) μ

public lemma hingeImage_eq_map (μ : Measure E) (v : E) :
    hingeImage μ v = μ.map (fun z => ⟪v, z⟫) :=
  mapOrZero_eq_map (by fun_prop)

variable {μ : Measure E} {P : E → ℝ → ℝ}

private theorem proj_hit (h : Hits μ P) (v : E) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => max (x-c) 0) (hingeImage μ v) ∧
      ∫ x, max (x-c) 0 ∂hingeImage μ v = P v c := by
  rw [hingeImage_eq_map, integrable_map_measure (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop)]
  exact ⟨h.calls v hc, h.integral v hc⟩

private theorem tail (h : Hits μ P) (v : E) {c : ℝ} (hc : 0 < c) :
    hingeImage μ v (Ioi c) < ∞ ∧
    Tendsto (fun t => (P v c - P v (c+t))/t) (𝓝[>] 0)
      (𝓝 (hingeImage μ v (Ioi c)).toReal) := by
  have hb := (proj_hit h v (half_pos hc)).1.const_mul (2/c)
  constructor
  · have hi : Integrable ((Ioi c).indicator (fun _ => (1:ℝ))) (hingeImage μ v) := by
      refine hb.mono' (measurable_const.indicator measurableSet_Ioi).aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      exact le_of_tendsto (quo_lim c x).norm (eventually_mem_nhdsWithin.mono fun _ ht =>
        bound hc ht x)
    rw [integrable_indicator_iff measurableSet_Ioi, integrableOn_const_iff] at hi
    simpa using hi
  · have he : Tendsto (fun t => ∫ x, quo c t x ∂hingeImage μ v) (𝓝[>] 0)
        (𝓝 (∫ x, (Ioi c).indicator (fun _ => 1) x ∂hingeImage μ v)) :=
      tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall fun _ => by unfold quo; fun_prop)
        (eventually_mem_nhdsWithin.mono fun _ ht => ae_of_all _ (bound hc ht)) hb
        (ae_of_all _ (quo_lim c))
    rw [integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul, mul_one] at he
    refine he.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
    obtain ⟨hi, e⟩ := proj_hit h v hc
    obtain ⟨hi', e'⟩ := proj_hit h v (add_pos hc ht)
    unfold quo
    rw [integral_div, integral_sub hi hi', e, e']

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] {ν : Measure F} {Q : F → ℝ → ℝ} {v : E} {w : F}

private theorem pos (h : Hits μ P) (k : Hits ν Q) (e : P v = Q w) :
    (hingeImage μ v).restrict (Ioi 0) = (hingeImage ν w).restrict (Ioi 0) := by
  have eqn c (hc : 0 < c) : hingeImage μ v (Ioi c) = hingeImage ν w (Ioi c) := by
    obtain ⟨hμ, ht⟩ := tail h v hc
    obtain ⟨hν, ht'⟩ := tail k w hc
    rw [e] at ht
    rw [← ENNReal.ofReal_toReal hμ.ne, ← ENNReal.ofReal_toReal hν.ne,
      tendsto_nhds_unique ht ht']
  have U : Ioi (0:ℝ) = ⋃ n : ℕ, Ioi (1/(n+1:ℝ)) := by
    ext x
    simp only [mem_iUnion, mem_Ioi]
    exact ⟨exists_nat_one_div_lt, fun ⟨_, h⟩ => lt_trans (by positivity) h⟩
  rw [U, Measure.restrict_iUnion_congr]
  intro n
  generalize hc : 1 / ((n:ℝ)+1) = c
  have hc0 : 0 < c := by rw [← hc]; positivity
  have : IsFiniteMeasure ((hingeImage μ v).restrict (Ioi c)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (tail h v hc0).1⟩
  have : IsFiniteMeasure ((hingeImage ν w).restrict (Ioi c)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (tail k w hc0).1⟩
  refine Measure.ext_of_Iic _ _ fun a => ?_
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _),
    Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
    Ioi_inter_Ioi, eqn c hc0, eqn _ (lt_max_of_lt_right hc0)]

private theorem neg (μ : Measure E) (v : E) :
    (hingeImage μ v).restrict (Iio 0) =
      ((hingeImage μ (-v)).restrict (Ioi 0)).map (- ·) := by
  have hm : hingeImage μ v = (hingeImage μ (-v)).map (- ·) := by
    rw [hingeImage_eq_map, hingeImage_eq_map,
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  rw [hm, Measure.restrict_map (by fun_prop) measurableSet_Iio,
    show (fun x : ℝ => -x) ⁻¹' Iio 0 = Ioi 0 by ext; simp]

public theorem Hits.proj_eq (h : Hits μ P) (k : Hits ν Q)
    (e : P v = Q w) (e' : P (-v) = Q (-w)) :
    (hingeImage μ v).restrict {0}ᶜ = (hingeImage ν w).restrict {0}ᶜ := by
  have hd : Disjoint (Iio (0:ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun _ ha hb => (mem_Iio.mp ha).not_gt hb
  rw [show {(0:ℝ)}ᶜ = Iio 0 ∪ Ioi 0 by ext; simp, Measure.restrict_union hd measurableSet_Ioi,
    Measure.restrict_union hd measurableSet_Ioi, neg μ, neg ν, pos h k e, pos h k e']

public theorem Hits.lintegral (h : Hits μ P) (k : Hits ν Q)
    (e : P v = Q w) (e' : P (-v) = Q (-w)) {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hz : f 0 = 0) :
    ∫⁻ z, f ⟪v, z⟫ ∂μ = ∫⁻ z, f ⟪w, z⟫ ∂ν := by
  have hs : Function.support f ⊆ {0}ᶜ := fun x hx he =>
    hx (by rwa [mem_singleton_iff.mp he])
  rw [← lintegral_map hf (by fun_prop)]
  conv_rhs => rw [← lintegral_map hf (by fun_prop)]
  rw [← hingeImage_eq_map, ← hingeImage_eq_map]
  rw [← setLIntegral_eq_of_support_subset hs, h.proj_eq k e e',
    setLIntegral_eq_of_support_subset hs]

public theorem Hits.integral_proj (h : Hits μ P) (k : Hits ν Q)
    (e : P v = Q w) (e' : P (-v) = Q (-w)) {f : ℝ → ℂ}
    (hf : Measurable f) (hz : f 0 = 0) :
    ∫ z, f ⟪v, z⟫ ∂μ = ∫ z, f ⟪w, z⟫ ∂ν := by
  have hs : ∀ x ∉ ({0}ᶜ : Set ℝ), f x = 0 := by simpa
  rw [← integral_map (by fun_prop) hf.aestronglyMeasurable]
  conv_rhs => rw [← integral_map (by fun_prop) hf.aestronglyMeasurable]
  rw [← hingeImage_eq_map, ← hingeImage_eq_map]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, h.proj_eq k e e',
    setIntegral_eq_integral_of_forall_compl_eq_zero hs]

end OAI.NumberTheory.Langlands.Bose

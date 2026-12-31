module

public import OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc.Radial
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveMore
public import OAI.NumberTheory.Langlands.TimeGroup.Lambda
import OAI.NumberTheory.Langlands.Beta

/-!
# Time slab costs for wave/contact intensity
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

open MeasureTheory.Langlands Langlands

open scoped NNReal

open _root_.MeasureTheory Langlands.TimeGroup Langlands.ArithmeticIntersections Langlands.FundamentalCurve
open scoped ENNReal

open Set Real

variable {K : Type}

/-- Symmetric slab; the parameter is exponential time. -/
def slab (A : ℝ) : Set (TimeGroup K) := {z | exp |z.1.toAdd| ≤ A}

lemma slab_compact [TopologicalSpace K] [CompactSpace K] (A : ℝ) :
    IsCompact (slab (K := K) A) := by
  have hp : IsProperMap (fun z : TimeGroup K ↦ z.1.toAdd) := isProperMap_fst_of_compactSpace
  apply (hp.isCompact_preimage (isCompact_Icc (a := -A) (b := A))).of_isClosed_subset
  · exact isClosed_le (by fun_prop) continuous_const
  · intro z hz
    exact abs_le.mp (show |z.1.toAdd| ≤ A by
      have h : exp |z.1.toAdd| ≤ A := hz
      linarith [add_one_le_exp |z.1.toAdd|])

lemma slab_ms [MeasurableSpace K] (A : ℝ) : MeasurableSet (slab (K := K) A) :=
  measurableSet_le ((show Continuous (fun x : Multiplicative ℝ ↦ x.toAdd) by fun_prop).measurable
    |>.comp measurable_fst |>.norm |>.exp) measurable_const

def rim (A : ℝ) : Set (TimeGroup K) := slab A \ slab (exp 1)

lemma rim_ms [MeasurableSpace K] (A : ℝ) : MeasurableSet (rim (K := K) A) :=
  (slab_ms A).diff (slab_ms _)

private def bill (A : ℝ) : Set ℝ := {t | 1 ≤ t ∧ exp t ≤ A}

private lemma bill_ms (A) : MeasurableSet (bill A) :=
  measurableSet_Ici.inter (measurableSet_le measurable_id.exp measurable_const)

private lemma bill_cost :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ A : ℝ, 1 ≤ A →
      betaMeasure univ (bill A) ≤ ENNReal.ofReal A * C := by
  have h := integrable_prime_exp univ (a := 1) (by norm_num)
  simp only [neg_mul,one_mul] at h
  refine ⟨archMeasure (1/2) (Ici 1) +
    (∫⁻ t, ENNReal.ofReal (exp (-t)) ∂primeMeasure univ), ?_,fun A hA ↦ ?_⟩
  · exact ENNReal.add_ne_top.mpr ⟨(archMeasure_Ici_lt_top (by norm_num) (by norm_num)).ne,
      ((hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ ↦ (exp_pos _).le))).mp h.2).ne⟩
  rw [betaMeasure, Measure.add_apply, mul_add]
  refine add_le_add ((measure_mono (show bill A ⊆ Ici 1 from fun _ h ↦ h.1)).trans
    (le_mul_of_one_le_left' (by simpa using hA))) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_indicator_one (bill_ms _)]
  refine lintegral_mono fun t ↦ ?_
  by_cases ht : t ∈ bill A
  · rw [indicator_of_mem ht, Pi.one_apply, ← ENNReal.ofReal_mul (by linarith)]
    simp [exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _), ht.2]
  rw [indicator_of_notMem ht]
  exact bot_le

variable [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [Wave K]

lemma rim_cost [Wave.Laws K] :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ A : ℝ, 1 ≤ A →
      lambda (Wave.omega K) (rim A) ≤ ENNReal.ofReal A ^ 2 * C := by
  obtain ⟨C,hc,b⟩ := bill_cost
  refine ⟨C+C, by finiteness, fun A ha ↦ ?_⟩
  let s := (fun z : TimeGroup K ↦ z.1.toAdd) ⁻¹' bill A
  have hs : MeasurableSet s := continuous_fst.toAdd.measurable (bill_ms A)
  have cost : Wave.omega K s ≤ ENNReal.ofReal A * C := by
    have h := b A ha
    have hsub : bill A ⊆ Ioi 0 := fun _ h ↦ zero_lt_one.trans_le h.1
    rwa [← Wave.Laws.marginal (K := K), Measure.restrict_apply (bill_ms A),
      inter_eq_left.mpr hsub, Measure.map_apply continuous_fst.toAdd.measurable (bill_ms A)] at h
  have sub : rim A ⊆ s ∪ Inv.inv ⁻¹' s := by
    intro z hz
    have gt : 1 ≤ |z.1.toAdd| := le_of_not_ge fun h ↦ hz.2 (exp_le_exp.mpr h)
    have v : |z.1.toAdd| ∈ bill A := ⟨gt,hz.1⟩
    rcases abs_choice z.1.toAdd with h|h
    · left; rw [h] at v; exact v
    · right; rw [h] at v; exact v
  have bound : Wave.omega K (rim A) ≤ ENNReal.ofReal A * (C+C) := by
    apply (measure_mono sub).trans
    apply (measure_union_le ..).trans
    rw [← Measure.map_apply measurable_inv hs, Wave.Laws.basic.map_inv_eq, mul_add]
    exact add_le_add cost cost
  rw [lambda, withDensity_apply _ (rim_ms _), pow_two, mul_assoc]
  apply le_trans _ (mul_le_mul_right bound _)
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (rim_ms _) fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
  exact (exp_le_exp.mpr (show z.1.toAdd / 2 ≤ |z.1.toAdd| by
    linarith [le_abs_self z.1.toAdd, abs_nonneg z.1.toAdd])).trans hz.1

omit [IsTopologicalGroup K] in
lemma center_cost [CompactSpace K] [Wave.Tails K] (q : LieQuotient K) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ L : ℝ, 1 ≤ L →
      (∫⁻ z in slab (exp 1), ENNReal.ofReal (radial L (TimeGroup.map q.proj z))
        ∂lambda (Wave.omega K)) ≤ C * ENNReal.ofReal L := by
  obtain ⟨c,hc,h⟩ := radial_cost (Wave.Tails.bound q) 1
  refine ⟨ENNReal.ofReal (exp 1) * ENNReal.ofReal c, by finiteness, fun L hl ↦ ?_⟩
  let f := (slab (exp 1)).indicator (fun z : TimeGroup q.G ↦ ENNReal.ofReal (radial L z))
  let p := TimeGroup.map q.proj
  have hf : Measurable f := (radial_meas _).ennreal_ofReal.indicator (slab_ms _)
  have b : (∫⁻ z, f (p z) ∂Wave.omega K) ≤ ENNReal.ofReal (c*L) := by
    have hzero : ({1}ᶜ : Set _).indicator f = f := by
      ext z
      by_cases hz : z = 1
      · subst z; simp [f,Set.indicator,radial_one]
      · simp [hz]
    rw [← lintegral_map hf (by fun_prop), ← hzero, lintegral_indicator (by measurability)]
    erw [← mapOrZero_eq_map (map_continuous p).measurable.aemeasurable]
    change ∫⁻ z, f z ∂(Wave.omegaOn q.proj) ≤ _
    unfold f
    rw [lintegral_indicator (slab_ms _)]
    simpa [slab] using h L hl
  rw [← lintegral_indicator (slab_ms _)]
  have e : (slab (exp 1)).indicator (fun z ↦ ENNReal.ofReal (radial L (p z))) = f ∘ p := by
    rfl
  rw [e, lambda, lintegral_withDensity_eq_lintegral_mul _
    (Measurable.ennreal_ofReal ((show Continuous _ by fun_prop).measurable))
    (hf.comp (by fun_prop)), mul_assoc, ← ENNReal.ofReal_mul hc]
  apply le_trans _ (mul_le_mul_right b _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z ↦ ?_
  change _ * f (p z) ≤ _
  by_cases hz : p z ∈ slab (exp 1)
  · apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    have h : |z.1.toAdd| ≤ 1 := exp_le_exp.mp hz
    exact exp_le_exp.mpr (by linarith [le_abs_self z.1.toAdd])
  simp [f,hz]

end OAI.NumberTheory.Langlands.BlochKato.TP.EdgeCalc

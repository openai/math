module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun.Amplify
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# The limit at the origin

The measures are decreasing in dyadic zoom, so we can test
the limit on intervals. Compute its mean there.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal

section Meet
variable {X : Type*} [MeasurableSpace X]

lemma meet_apply {μ : ℕ → Measure X} (h : Antitone μ)
    {s : Set X} (hs : MeasurableSet s) (fin : μ 0 s < ∞) :
    (⨅ j, μ j) s = ⨅ j, μ j s := by
  refine le_antisymm (le_iInf fun j => (iInf_le μ j) s) ?_
  let ν j := (μ j).restrict s
  have hν : Antitone ν := fun _ _ e => Measure.restrict_mono Subset.rfl (h e)
  have : IsFiniteMeasure (ν 0) := isFiniteMeasure_restrict.mpr fin.ne
  have add {f : ℕ → Set X} (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Function.onFun Disjoint f)) :
      (⨅ j, ν j (⋃ i, f i)) = ∑' i, ⨅ j, ν j (f i) := by
    have eq j : (∫⁻ i, ν j (f i) ∂Measure.count) = ν j (⋃ i, f i) := by
      rw [lintegral_count,measure_iUnion hd hf]
    rw [← lintegral_count, lintegral_iInf (f := fun j i => ν j (f i)) (fun _ => measurable_of_countable _)
      (fun _ _ e _ => hν e _) (by rw [eq]; exact measure_ne_top _ _)]
    simp only [eq]
  let m := Measure.ofMeasurable (fun t _ => ⨅ j, ν j t) (by simp) @add
  have le : m ≤ ⨅ j, μ j := le_iInf fun j => Measure.le_iff.mpr fun t ht =>
    (Measure.ofMeasurable_apply _ ht).trans_le ((iInf_le _ j).trans (Measure.restrict_le_self t))
  refine le_trans ?_ (le s)
  unfold m
  rw [Measure.ofMeasurable_apply _ hs]
  simp [ν]

end Meet

lemma density_bounds {t : ℝ} (ht : 0 < t) :
    t * idDensity t ∈ Icc (1 / 2) ((1+t) / 2) := by
  constructor
  · have hp : 0 < 1 - Real.exp (-t) := by simpa using ht
    rw [idDensity_of_pos ht]
    field_simp
    linarith [Real.add_one_le_exp (-t)]
  · simpa [abs_of_pos ht] using abs_mul_idDensity_le t

lemma log_integral (g : ℝ → ℝ≥0∞) (a l u : ℝ) :
    (∫⁻ t in Icc (Real.exp (a+l)) (Real.exp (a+u)), g t) =
    ∫⁻ x in Icc l u, ENNReal.ofReal (Real.exp (a+x)) * g (Real.exp (a+x)) := by
  rw [← Real.image_exp_Icc, ← translate_Icc, image_image]
  apply lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Icc
  · intro x _
    apply HasDerivAt.hasDerivWithinAt
    simpa using ((hasDerivAt_id' x).const_add a).exp
  · exact fun _ _ _ _ h => Real.exp_le_exp.mpr (by gcongr)

lemma ideal_bounds (a l u : ℝ) :
    ideal false (Icc (Real.exp (a+l)) (Real.exp (a+u))) ∈
      Icc (ENNReal.ofReal (1 / 2) * volume (Icc l u))
        (ENNReal.ofReal ((1 + Real.exp (a+u)) / 2) * volume (Icc l u)) := by
  rw [ideal, withDensity_apply _ measurableSet_Icc, log_integral]
  simp_rw [rate, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← setLIntegral_const]
  constructor
  · exact lintegral_mono fun _ => ENNReal.ofReal_le_ofReal (density_bounds (Real.exp_pos _)).1
  · refine setLIntegral_mono' measurableSet_Icc fun x hx => ENNReal.ofReal_le_ofReal
      ((density_bounds (Real.exp_pos _)).2.trans ?_)
    gcongr
    exact hx.2

@[expose] public def offset (j : ℕ) : ℝ := -(j * Real.log 2)

namespace Tint
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (T : Tint P)

@[expose] public def lens (ω : Ω) (j : ℕ) := zoom (T.μ ω false) (offset j)

@[expose] public def tangent (ω : Ω) : Measure ℝ := ⨅ j, T.lens ω j

public instance (ω j) : IsLocallyFiniteMeasure (T.lens ω j) := (T.loc ω false).zoom_lf _

public lemma tangent_le (ω j) : T.tangent ω ≤ T.lens ω j := iInf_le _ _

public instance (ω) : IsLocallyFiniteMeasure (T.tangent ω) :=
  ⟨fun x => ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith),
    (T.tangent_le ω 0 _).trans_lt isCompact_Icc.measure_lt_top⟩⟩

public lemma anti : ∀ᵐ ω ∂P, Antitone (T.lens ω) := by
  filter_upwards [T.comp] with ω h
  apply antitone_nat_of_succ_le
  intro j
  have e := h.amplify (T.loc ω false) (offset (j+1)) 2 (by decide)
  push_cast at e
  rwa [show offset (j+1) + Real.log 2 = offset j by unfold offset; push_cast; ring] at e

variable (l u : ℝ)

lemma lens_mean_limit :
    Tendsto (fun j => ∫⁻ ω, T.lens ω j (Icc l u) ∂P) atTop
      (𝓝 (ENNReal.ofReal (1/2) * volume (Icc l u))) := by
  have hoff : Tendsto offset atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num)))
  have hsmall : Tendsto (fun j => Real.exp (offset j + u)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_right atBot u tendsto_id).comp hoff)
  obtain ⟨δ,hδ,h⟩ := T.clean_near
  have hi : Tendsto (fun j => ENNReal.ofReal ((1 + Real.exp (offset j + u)) / 2) * volume (Icc l u)) atTop
      (𝓝 (ENNReal.ofReal (1/2) * volume (Icc l u))) := by
    simpa only [add_zero] using
      (ENNReal.Tendsto.mul_const (b := volume (Icc l u)) (ENNReal.tendsto_ofReal ((hsmall.const_add 1).div_const 2))
        (Or.inr (isCompact_Icc.measure_ne_top)))
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun j => (ideal_bounds _ _ _).1) (fun j => (ideal_bounds _ _ _).2)).congr' ?_
  filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with j hj
  simp only [lens, zoom_Icc]
  exact (T.mean _ measurableSet_Icc fun x hx =>
    h ⟨(Real.exp_pos _).trans_le hx.1,hx.2.trans_lt hj⟩).symm

public lemma tangent_paid :
    Paid P (fun ω => T.tangent ω (Icc l u))
      (ENNReal.ofReal (1/2) * volume (Icc l u)) := by
  have hm j : AEMeasurable (fun ω => T.lens ω j (Icc l u)) P := by
    simp only [lens, zoom_Icc]
    exact (T.meas _ measurableSet_Icc).aemeasurable
  have lim : ∀ᵐ ω ∂P, Tendsto (fun j => T.lens ω j (Icc l u)) atTop
      (𝓝 (T.tangent ω (Icc l u))) := by
    filter_upwards [T.anti] with ω h
    rw [tangent, meet_apply h measurableSet_Icc isCompact_Icc.measure_lt_top]
    exact tendsto_atTop_iInf fun _ _ e => h e _
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hm lim,
    tendsto_nhds_unique (lintegral_tendsto_of_tendsto_of_antitone hm
      (T.anti.mono fun _ h _ _ e => h e _) ?_ lim) (T.lens_mean_limit _ _)⟩
  simp only [lens, zoom_Icc]
  exact T.finite _ isCompact_Icc fun h => (Real.exp_pos _).not_ge h.1

end Tint
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Wild.Sun

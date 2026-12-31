module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Metrizable.Urysohn

/-! Compactness for local-vague limits when the approximants may have moving singularities. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open Filter MeasureTheory Set Topology
open scoped ENNReal CompactlySupported

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]

def Vague (s : ι → Measure X) (l : Filter ι) (μ : Measure X) : Prop :=
  ∀ f : X → ℝ, Continuous f → HasCompactSupport f →
    Tendsto (fun i => ∫ x, f x ∂s i) l (𝓝 (∫ x, f x ∂μ))

def LocBound (s : ι → Measure X) (l : Filter ι) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ i in l, s i K ≤ C

variable [T2Space X] [BorelSpace X]
    {s : ι → Measure X} {l : Filter ι} {μ : Measure X}

omit [T2Space X] in
lemma LocBound.integrable (h : LocBound s l) {f : X → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) : ∀ᶠ i in l, Integrable f (s i) := by
  obtain ⟨C,hC,h⟩ := h _ hc
  filter_upwards [h] with i hi
  rw [← integrableOn_iff_integrable_of_support_subset (subset_closure : _ ⊆ tsupport f)]
  have : IsFiniteMeasure ((s i).restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr (hi.trans_lt hC.lt_top).ne
  change Integrable f ((s i).restrict (tsupport f))
  exact hf.integrable_of_hasCompactSupport hc

omit [T2Space X] [BorelSpace X] in
private lemma conv (u : Ultrafilter ι) (h : LocBound s u)
    {f : X → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ r, Tendsto (fun i => ∫ x, f x ∂s i) (u : Filter ι) (𝓝 r) := by
  obtain ⟨M,hM⟩ := ((hc.isCompact_range hf).image continuous_norm).bddAbove
  obtain ⟨C,hC,h⟩ := h _ hc
  obtain ⟨x,-,hx⟩ := (isCompact_closedBall (0 : ℝ) (|M| * C.toReal)).ultrafilter_le_nhds
      (u.map (fun i => ∫ x, f x ∂s i)) (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), _ from by
        filter_upwards [h] with i hi
        simp only [Metric.mem_closedBall,dist_zero_right]
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
            (s := tsupport f) (fun _ => image_eq_zero_of_notMem_tsupport)]
        refine le_trans (norm_setIntegral_le_of_norm_le_const_ae (hi.trans_lt hC.lt_top)
          (C := |M|) (Eventually.of_forall (fun y =>
            le_trans (hM ⟨_,mem_range_self y,rfl⟩) (le_abs_self M)))) ?_
        exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hC hi) (abs_nonneg _)))
  exact ⟨x, hx⟩

variable [LocallyCompactSpace X]

theorem exists_vague_ultra (u : Ultrafilter ι) (h : LocBound s u) :
    ∃ μ : Measure X, IsFiniteMeasureOnCompacts μ ∧ Vague s u μ := by
  choose r hr using fun f : C_c(X, ℝ) => conv u h f.continuous f.hasCompactSupport
  have hi (f : C_c(X, ℝ)) := h.integrable f.continuous f.hasCompactSupport
  let L : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := r
      map_add' := by
        intro f g
        apply tendsto_nhds_unique (hr _)
        apply ((hr f).add (hr g)).congr'
        filter_upwards [hi f, hi g] with i hf hg using (integral_add hf hg).symm
      map_smul' := by
        intro c f
        exact tendsto_nhds_unique (hr _) (((hr f).const_smul c).congr (fun i => (integral_smul _ _).symm))
      monotone' := by
        intro f g hfg
        apply le_of_tendsto_of_tendsto (hr f) (hr g)
        filter_upwards [hi f, hi g] with i hf hg using integral_mono hf hg hfg }
  refine ⟨RealRMK.rieszMeasure L, inferInstance, ?_⟩
  intro f hf hc
  let g : C_c(X, ℝ) := ⟨⟨f,hf⟩, hc⟩
  change Tendsto _ _ (𝓝 (∫ x, g x ∂_))
  rw [RealRMK.integral_rieszMeasure L g]
  exact hr g

/-- Compact-open sandwich for local-vague convergence. -/
theorem Vague.sandwich [IsFiniteMeasureOnCompacts μ] (h : Vague s l μ) (hb : LocBound s l)
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hle : K ⊆ U) (r : ℝ≥0∞) :
    (r < μ K → ∀ᶠ i in l, r < s i U) ∧ (μ U < r → ∀ᶠ i in l, s i K < r) := by
  obtain ⟨f,h1,h0,hc,h01⟩ := exists_continuous_one_zero_of_isCompact hK hU.isClosed_compl
    (disjoint_compl_right.mono_left hle)
  let L (ν : Measure X) := ∫⁻ x, ENNReal.ofReal (f x) ∂ν
  have ht : Tendsto (fun i => L (s i)) l (𝓝 (L μ)) := by
    have hp (ν : Measure X) (hi : Integrable f ν) :=
      ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => (h01 x).1))
    unfold L
    rw [← hp μ (f.continuous.integrable_of_hasCompactSupport hc)]
    apply ((ENNReal.continuous_ofReal.tendsto _).comp (h f f.continuous hc)).congr'
    filter_upwards [hb.integrable f.continuous hc] with i hi using hp _ hi
  have lo (ν : Measure X) : ν K ≤ L ν := by
    rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · simp [hx,h1 hx]
    simp [hx]
  have up (ν : Measure X) : L ν ≤ ν U := by
    rw [← lintegral_indicator_one hU.measurableSet]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ U
    · simpa [hx] using ENNReal.ofReal_le_ofReal (h01 x).2
    simp [hx,h0 hx]
  constructor
  · intro hr
    filter_upwards [ht.eventually (lt_mem_nhds (hr.trans_le (lo μ)))] with i hi
    exact hi.trans_le (up _)
  · intro hr
    filter_upwards [ht.eventually (gt_mem_nhds ((up μ).trans_lt hr))] with i hi
    exact (lo _).trans_lt hi

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

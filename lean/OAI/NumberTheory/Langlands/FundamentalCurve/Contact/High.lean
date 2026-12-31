module

public import OAI.NumberTheory.Langlands.FiberBand
public import OAI.NumberTheory.Langlands.GoodContact
public import OAI.NumberTheory.Langlands.TimeGroup.Marginal
public import OAI.NumberTheory.Langlands.Profile.Fee
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Translation
import OAI.NumberTheory.Langlands.Profile.CoverLimits

/-! Translation to high time, and fees of Borel tests. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open Langlands

open _root_.MeasureTheory Langlands.TimeGroup Filter Set _root_.Topology
open scoped ENNReal

variable {G : Type*} [Group G] [TopologicalSpace G]

@[expose] def highTime (D : ClosedSubgroup (TimeGroup G)) : Filter D :=
  comap (tau D) atTop

variable {D : ClosedSubgroup (TimeGroup G)} {p : ℝ}

lemma tau_high : Tendsto (tau D) (highTime D) atTop := tendsto_comap

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] [SecondCountableTopology G]

lemma high_neBot (hp : HasPeriod D p) : (highTime D).NeBot := by
  have : ∀ r : ℝ, ∃ d : D, r ≤ tau D d := by
    intro r
    have := hp.beta_Ico (show UnitBand D (span D) from ⟨1,by simp⟩) r
    by_contra! hn
    rw [show tau D ⁻¹' Ico r (r + span D) = ∅ from eq_empty_of_forall_notMem
      (fun d h => (hn d).not_ge h.1), measure_empty] at this
    exact (ENNReal.ofReal_pos.mpr (span_pos D)).ne this
  exact comap_neBot_iff_frequently.mpr (frequently_atTop.mpr fun r =>
    (this r).elim fun d hd => ⟨_,hd,mem_range_self d⟩)

structure High (D : ClosedSubgroup (TimeGroup G)) (p : ℝ) (μ : Measure (TimeGroup G)) : Prop where
  good : GoodContact D μ
  period : HasPeriod D p
  marg : (μ.map (fun z => z.1.toAdd)).restrict (Ioi 0) = positiveMarginal p

variable [T2Space G]

omit [CompactSpace G] [SecondCountableTopology G] [T2Space G] in
lemma eventually_disjoint {K : Set (TimeGroup G)} (hK : IsCompact K) (B : Profile G) :
    ∀ᶠ d : D in highTime D, Disjoint K (tsupport (B.right d)) := by
  let t (z : TimeGroup G) := z.1.toAdd
  have ht : Continuous t := continuous_fst.toAdd
  obtain ⟨a,ha⟩ := (hK.image ht).bddAbove
  obtain ⟨b,hb⟩ := (B.hasCompactSupport.image ht).bddBelow
  filter_upwards [tau_high.eventually (eventually_gt_atTop (a-b))] with d hd
  have hm : tsupport (B.right d) ⊆ (· * (d : TimeGroup G)⁻¹) ⁻¹' tsupport B :=
    closure_minimal (fun _ hx => subset_tsupport _ hx)
      ((isClosed_tsupport _).preimage (by fun_prop))
  refine disjoint_left.mpr fun x hx hx' => ?_
  have hx : t x ≤ a := ha (mem_image_of_mem _ hx)
  have : b ≤ t x + -tau D d := hb ⟨x*_,hm hx',rfl⟩
  linarith

namespace High

variable {μ} (h : High D p μ)
include h

theorem tendsto_right {f : TimeGroup G → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun d : D => ∫ z, f (z * (d : TimeGroup G)⁻¹) ∂μ) (highTime D)
      (𝓝 (∫ z : D, f z ∂beta _)) := by
  have he : IsClosed (D : Set (TimeGroup G)) := D.isClosed'
  refine ((translates h.good h.period h.marg).tendsto_translate
    (hf.comp continuous_subtype_val)
    (hc.comp_isClosedEmbedding he.isClosedEmbedding_subtypeVal)).congr ?_
  intro d
  suffices ∫ z, f ((d : TimeGroup G)⁻¹ * z) ∂μ = ∫ z, f (z * (d : TimeGroup G)⁻¹) ∂μ by
    rw [← this]
    conv_rhs => rw [← (preserving_subtype h.good).map_eq,
      integral_map measurable_subtype_coe.aemeasurable (by fun_prop)]
    rfl
  conv_lhs =>
    rw [← h.good.conj d d.prop, integral_map (by fun_prop) (by fun_prop)]
  simp only [← mul_assoc, inv_mul_cancel, one_mul]

theorem tendsto_fee_right {A : Profile G} (hA : Continuous A) :
    Tendsto (fun d : D => (A.right d).fee μ) (highTime D)
      (𝓝 (ENNReal.ofReal (∫ d : D, A d ∂beta _))) := by
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (h.tendsto_right hA A.hasCompactSupport)).congr' ?_
  filter_upwards [eventually_disjoint (D := D) (isCompact_singleton (x := 1)) A] with d hd
  rw [Profile.fee_eq _ ((Profile.integrable_iff_fee _).mpr
    (Profile.fee_lt_top h.good.finite (disjoint_left.mp hd rfl)))]
  rfl

omit [T2Space G] in
private lemma beta_le {S : Set ℝ} (hS : MeasurableSet S) (hpos : S ⊆ Ioi 0) :
    beta D (tau D ⁻¹' S) ≤ onSubgroup D μ (tau D ⁻¹' S) := by
  have hm : ((onSubgroup D μ).map (tau D)).restrict (Ioi 0) = positiveMarginal p :=
    (translates h.good h.period h.marg).marg
  rw [← Measure.map_apply (continuous_tau D).measurable hS,
      ← Measure.map_apply (continuous_tau D).measurable hS]
  have he (m : Measure ℝ) : (m.restrict (Ioi 0)) S = m S := by
    rw [Measure.restrict_apply hS, inter_eq_left.mpr hpos]
  conv_rhs => rw [← he, hm]
  obtain rfl|hp := h.period.nonneg.eq_or_lt
  · rw [positiveMarginal_zero, he, withDensity_apply _ hS, h.period.beta_time_zero,
        ← setLIntegral_one]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with t ht
    have : 0 < t := hpos ht
    have ht := Real.exp_lt_one_iff.mpr (show -2*t < 0 by linarith)
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_inv₀ (by linarith) |>.mpr
      (sub_le_self _ (Real.exp_pos _).le))
  · rw [positiveMarginal_pos hp, he, h.period.beta_time_pos hp]

omit h [T2Space G] in
private lemma average (m : Measure D) [SFinite m] {g : D → ℝ≥0∞} (hg : Measurable g)
    {S : Set D} (hs : MeasurableSet S) :
    ∫⁻ d in S, ∫⁻ z, g (z * d⁻¹) ∂m ∂beta D =
      ∫⁻ u, g u * m ((u⁻¹ * ·) ⁻¹' S) ∂beta D := by
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by unfold Function.uncurry; fun_prop))]
  let f (z u : D) := S.indicator (fun _ => (1:ℝ≥0∞)) (u⁻¹ * z) * g u
  have hz (z) : ∫⁻ d in S, g (z * d⁻¹) ∂beta D = ∫⁻ u, f z u ∂beta D := by
    rw [← lintegral_indicator hs]
    conv_rhs => rw [← lintegral_mul_left_eq_self _ z, ← lintegral_inv_eq_self]
    apply lintegral_congr; intro d
    dsimp [f]
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    simp [indicator]
  simp_rw [hz]
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_const.indicator hs).comp (measurable_snd.inv.mul measurable_fst)).mul
      (hg.comp measurable_snd)
  rw [lintegral_lintegral_swap hf.aemeasurable]
  apply lintegral_congr; intro u
  change (∫⁻ z, ((u⁻¹ * ·) ⁻¹' S).indicator (fun _ => (1:ℝ≥0∞)) z * g u ∂m) = _
  have hm := hs.preimage (measurable_const_mul u⁻¹)
  rw [lintegral_mul_const _ (measurable_const.indicator hm), lintegral_indicator hm, setLIntegral_one,
    mul_comm]

omit h in
private lemma exists_ge {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {S : Set X} (hs : MeasurableSet S) (hp : 0 < ν S) {f : X → ℝ≥0∞}
    {c : ℝ≥0∞} (hc : c * ν S ≠ ∞) (h : c * ν S ≤ ∫⁻ x in S, f x ∂ν) :
    ∃ x ∈ S, c ≤ f x := by
  by_contra! hn
  have hf : ∀ᵐ x ∂ν.restrict S, f x < c := (ae_restrict_mem hs).mono hn
  have : (ae (ν.restrict S)).NeBot :=
    ae_neBot.mpr (fun h => hp.ne' (by rw [← Measure.restrict_apply_univ, h]; rfl))
  rw [← setLIntegral_const] at h hc
  have hle : f ≤ᵐ[ν.restrict S] fun _ => c := hf.mono fun _ hx => hx.le
  exact h.not_gt (lintegral_strict_mono_of_ae_le_of_frequently_ae_lt aemeasurable_const
    ((lintegral_mono_ae hle).trans_lt (lt_top_iff_ne_top.mpr hc)).ne
    hle (hf.frequently.mono fun _ hx => hx.ne))

/-- The Haar lower bound for a Borel test holds frequently, even without
epsilon slack. Average shifts over a high time band, using that the time
marginal there dominates Haar. -/
theorem frequently_le_fee_right (A : Profile G) :
    ∃ᶠ d : D in highTime D,
      ENNReal.ofReal (∫ u : D, A u ∂beta _) ≤ (A.right d).fee μ := by
  intro hn
  obtain ⟨r,hr⟩ : ∃ r, ∀ d : D, r ≤ tau D d →
      ¬ ENNReal.ofReal (∫ u : D, A u ∂beta _) ≤ (A.right d).fee μ := by
    obtain ⟨_,hs,h⟩ := hn
    obtain ⟨r,hr⟩ := mem_atTop_sets.mp hs
    exact ⟨r,fun _ hge => h (hr _ hge)⟩
  obtain ⟨b,hb⟩ := (A.hasCompactSupport.image continuous_fst.toAdd).bddBelow
  obtain ⟨a,hra,ha⟩ := exists_gt (max r (-b)) |>.imp fun _ => max_lt_iff.mp
  let l := span D
  let S := tau D ⁻¹' Ico a (a + l)
  have hs : MeasurableSet S := measurableSet_Ico.preimage (continuous_tau D).measurable
  have hl : UnitBand D l := ⟨1,by simp [l]⟩
  have he : beta D S = ENNReal.ofReal l := h.period.beta_Ico hl a
  suffices ∃ d ∈ S, ENNReal.ofReal (∫ u : D, A u ∂beta _) ≤ (A.right d.1).fee μ from
    let ⟨d,hd,h⟩ := this; hr d (hra.le.trans hd.1) h
  refine exists_ge hs (he.symm ▸ ENNReal.ofReal_pos.mpr (span_pos D) : 0 < beta D S)
    (by rw [he]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
  let m := onSubgroup D μ
  let g (u : D) := ENNReal.ofReal (A u)
  have : SigmaFinite m := h.good.finite_onSubgroup.sigmaFinite
  have hf (d : D) : (A.right d).fee μ = ∫⁻ z, g (z * d⁻¹) ∂m :=
    (h.good.preserving_subtype.lintegral_comp
      (A.right d).measurable.ennreal_ofReal).symm
  simp_rw [hf]
  have hg : Measurable g := (A.measurable.comp measurable_subtype_coe).ennreal_ofReal
  have hi : Integrable (fun u : D => A u) (beta _) := by
    simpa using A.integrable_coset D 1
  rw [average _ hg hs, ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ => A.nonneg _)]
  change (∫⁻ u, g u ∂beta D) * _ ≤ _
  rw [← lintegral_mul_const _ hg]
  apply lintegral_mono; intro u
  by_cases hu : A u = 0
  · simp [g,hu]
  refine mul_le_mul' le_rfl ?_
  have hb' : b ≤ tau D u := hb ⟨_,subset_tsupport _ hu,rfl⟩
  let c := tau D u + a
  have he' : ((u⁻¹ * ·) ⁻¹' S) = tau D ⁻¹' Ico c (c+l) := by
    ext
    simp only [S,c,mem_preimage,mem_Ico,tau_mul,tau_inv]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  rw [he',he, ← h.period.beta_Ico hl c]
  have hc : 0 < c := by unfold c; linarith
  exact h.beta_le measurableSet_Ico fun _ hx => hc.trans_le hx.1

end High
end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

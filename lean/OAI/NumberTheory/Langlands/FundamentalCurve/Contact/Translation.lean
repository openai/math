module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.TimeGroup.Marginal
public import OAI.NumberTheory.Langlands.OnContact
import OAI.NumberTheory.Langlands.FundamentalCurve.Contact.Vague

/-! Translation to high time (Paper 2, (20.8)). -/



noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Contact

open Langlands

open Langlands.TimeGroup Filter _root_.MeasureTheory Set _root_.Topology
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Hypotheses to study translation to high time in D. -/
public structure Translates (D : ClosedSubgroup (TimeGroup G)) (p : ℝ) (m : Measure D) : Prop where
  period : HasPeriod D p
  marg : (m.map (tau D)).restrict (Ioi 0) = positiveMarginal p
  pos : ∀ {x : D}, x ≠ 1 → ∀ {U}, U ∈ 𝓝 x → 0 < m U
  triangle : ∀ {I J : Set D} {r : ℝ},
    IsCompact I → IsCompact J → 1 ∉ I → 1 ∉ J → 1 ∉ I * J →
    (∀ x ∈ I, r ≤ Real.exp (tau D x)) →
    min (m I) (ENNReal.ofReal r * m J) ≤ m (I * J)

namespace Translates

open MeasureTheory.Langlands

variable {D : ClosedSubgroup (TimeGroup G)} {m : Measure D} {p : ℝ}

private abbrev high (D : ClosedSubgroup (TimeGroup G)) := comap (tau D) atTop

private def shift (m : Measure D) (a : D) := mapOrZero (a⁻¹ * ·) m

variable (h : Translates D p m)
include h

omit [T2Space G] in
private lemma tendsto_shift_time {S : Set ℝ} (hS : MeasurableSet S) (hSc : IsCompact (closure S)) :
    Tendsto (fun a => shift m a (tau D ⁻¹' S)) (high D) (𝓝 (beta D (tau D ⁻¹' S))) := by
  apply (h.period.marginal_tendsto h.marg hS hSc).congr
  intro a
  have hm := (continuous_tau D).measurable
  rw [Measure.map_apply hm (show MeasurableSet {t | -tau D a + t ∈ S} from hS.preimage (measurable_const.add measurable_id')),
      shift, mapOrZero_eq_map (measurable_const_mul _).aemeasurable,
      Measure.map_apply (measurable_const_mul _) (hS.preimage hm)]
  rfl

omit [T2Space G] in
private lemma locBound : LocBound (shift m) (high D) := by
  intro K hK
  have hI := hK.image (continuous_tau D)
  obtain ⟨C,hc,hC⟩ := exists_between (((proper_tau D).isCompact_preimage hI).measure_lt_top (μ := beta D))
  exact ⟨C, hC.ne,
    ((h.tendsto_shift_time hI.measurableSet hI.closure).eventually (gt_mem_nhds hc)).mono
      (fun _ ha => (measure_mono (subset_preimage_image _ K)).trans (le_of_lt ha))⟩

omit h [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private lemma eventually_positive {I : Set D} (hi : IsCompact I) (r : ℝ) :
    ∀ᶠ a in high D, ∀ x : D, a⁻¹ * x ∈ I → r < tau D x := by
  obtain ⟨b,hb⟩ := (hi.image (continuous_tau D)).bddBelow
  have ht : Tendsto (tau D) (high D) atTop := tendsto_comap
  filter_upwards [ht.eventually (eventually_gt_atTop (r-b))] with a ha x hx
  have : b ≤ tau D (a⁻¹ * x) := hb (mem_image_of_mem _ hx)
  rw [tau_mul,tau_inv] at this
  linarith

omit [CompactSpace G] in
private lemma eventually_compare {I J : Set D} (hi : IsCompact I) (hj : IsCompact J)
    (hne : 1 ∉ J) (hpos : m J ≠ 0) (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    ∀ᶠ a in high D, r < shift m a I → r < shift m a (I * J) := by
  let d := (r / m J).toReal
  have hd : r < ENNReal.ofReal (Real.exp d) * m J := by
    rw [← ENNReal.div_lt_iff (Or.inl hpos) (Or.inr hr)]
    apply (ENNReal.toReal_lt_toReal (ENNReal.div_lt_top hr hpos).ne
      ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    change d < Real.exp d
    linarith [Real.add_one_le_exp d]
  filter_upwards [eventually_positive hi 0, eventually_positive hi d,
    eventually_positive (hi.mul hj) 0] with a hi0 hid hij
  rw [shift, mapOrZero_eq_map (measurable_const_mul _).aemeasurable,
      Measure.map_apply (measurable_const_mul _) hi.measurableSet,
      Measure.map_apply (measurable_const_mul _) (hi.mul hj).measurableSet]
  intro hr'
  let U := (a⁻¹ * ·) ⁻¹' I
  have hU : IsCompact U := (Homeomorph.mulLeft a⁻¹).isProperMap.isCompact_preimage hi
  have hs : U * J ⊆ (a⁻¹ * ·) ⁻¹' (I * J) := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [mem_preimage, ← mul_assoc]; exact mul_mem_mul hx hy
  exact (lt_min hr' hd).trans_le ((h.triangle hU hj
      (fun h => lt_irrefl _ (hi0 1 h)) hne (fun h => lt_irrefl _ (hij 1 (hs h)))
      (fun x hx => Real.exp_le_exp.mpr (hid x hx).le)).trans (measure_mono hs))

section

variable {u : Ultrafilter D} (hu : (u : Filter D) ≤ high D)
  {ν : Measure D} [IsFiniteMeasureOnCompacts ν]
  (hv : Vague (shift m) u ν)
include hu hv

private lemma sandwich {K U : Set D} (hK : IsCompact K) (hU : IsOpen U) (hle : K ⊆ U) (r : ℝ≥0∞) :
    (r < ν K → ∀ᶠ i in (u : Filter D), r < shift m i U) ∧
    (ν U < r → ∀ᶠ i in (u : Filter D), shift m i K < r) := by
  refine Vague.sandwich hv ?_ hK hU hle r
  intro K hK
  obtain ⟨C,hC,h⟩ := h.locBound K hK
  exact ⟨C,hC,h.filter_mono hu⟩

private lemma compact_le {K U : Set D} (hK : IsCompact K) (hU : IsOpen U)
    (x : D) (hle : ∀ y ∈ K, y * x ∈ U) : ν K ≤ ν U := by
  by_cases hx : x = 1
  · exact measure_mono (fun y hy => by simpa [hx] using hle y hy)
  obtain ⟨I',J',hi',hj',hki,hxj,hs⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := x)) (hU.preimage continuous_mul) (by
      rintro ⟨y,z⟩ ⟨hy,hz⟩
      obtain rfl : z = x := hz
      exact hle _ hy)
  obtain ⟨I,hi,hki,hii⟩ := exists_compact_between hK hi' hki
  obtain ⟨J,hj,hxj,hjj⟩ := exists_compact_between isCompact_singleton
    (hj'.inter (isOpen_compl_singleton (x := 1))) (subset_inter hxj (singleton_subset_iff.mpr hx))
  have hj1 : 1 ∉ J := fun h => (hjj h).2 rfl
  have hjpos : 0 < m J := h.pos hx (mem_interior_iff_mem_nhds.mp (singleton_subset_iff.mp hxj))
  have hs' : I * J ⊆ U := by
    rintro _ ⟨i,hi,j,hj,rfl⟩
    exact @hs (i,j) ⟨hii hi,(hjj hj).1⟩
  by_contra! hn
  obtain ⟨r,rU,rK⟩ := exists_between hn
  have H1 := (h.sandwich hu hv hK isOpen_interior hki r).1 rK
  have H2 := (h.sandwich hu hv (hi.mul hj) hU hs' r).2 rU
  have H3 := h.eventually_compare hi hj hj1 hjpos.ne' r (rK.trans_le le_top).ne
  obtain ⟨i,hi,hj,h⟩ := (H1.and (H2.and (H3.filter_mono hu))).exists
  exact (h (hi.trans_le (measure_mono interior_subset))).not_gt hj

private lemma right_le (x : D) {s : Set D} (hs : MeasurableSet s) :
    ν ((· * x) ⁻¹' s) ≤ ν s := by
  rw [(hs.preimage (measurable_mul_const x)).measure_eq_iSup_isCompact, s.measure_eq_iInf_isOpen ν]
  exact iSup_le fun K => iSup_le fun hsK => iSup_le fun hK =>
    le_iInf fun U => le_iInf fun hsU => le_iInf fun hU =>
      h.compact_le hu hv hK hU x (fun _ hy => hsU (hsK hy))

private lemma center_eq :
    ν (TimeGroup.center D) = beta D (TimeGroup.center D) := by
  let S := Icc (-(TimeGroup.span D)/2) ((TimeGroup.span D)/2)
  have hc : IsCompact S := isCompact_Icc
  apply le_antisymm
  · let b := (beta D).map (tau D)
    have hm := (continuous_tau D).measurable
    have : IsFiniteMeasureOnCompacts b := ⟨fun K hK => by
      rw [show b = _ from rfl, Measure.map_apply hm hK.measurableSet]
      exact ((proper_tau D).isCompact_preimage hK).measure_lt_top⟩
    have hb : beta D (TimeGroup.center D) = b S := (Measure.map_apply hm hc.measurableSet).symm
    rw [hb, S.measure_eq_iInf_isOpen b]
    refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => ?_
    obtain ⟨K,hK,hsK,hKU⟩ := exists_compact_between hc hU hs
    apply le_trans _ (measure_mono hKU)
    rw [show b K = _ from Measure.map_apply hm hK.measurableSet]
    by_contra! hn
    obtain ⟨r,rK,rS⟩ := exists_between hn
    have e1 := (h.sandwich hu hv (TimeGroup.center D).isCompact
      (isOpen_interior.preimage (continuous_tau D)) (preimage_mono hsK) r).1 rS
    have e2 := (h.tendsto_shift_time hK.measurableSet hK.closure).eventually (gt_mem_nhds rK)
    obtain ⟨i,hi,hj⟩ := (e1.and (e2.filter_mono hu)).exists
    exact hi.not_ge ((measure_mono (preimage_mono interior_subset)).trans (le_of_lt hj))
  · rw [Set.measure_eq_iInf_isOpen _ ν]
    refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU => ?_
    by_contra! hn
    obtain ⟨r,rU,rS⟩ := exists_between hn
    have e1 := (h.sandwich hu hv (TimeGroup.center D).isCompact hU hs r).2 rU
    have e2 := (h.tendsto_shift_time hc.measurableSet hc.closure).eventually (lt_mem_nhds rS)
    obtain ⟨i,hi,hj⟩ := (e1.and (e2.filter_mono hu)).exists
    exact hi.not_gt hj

private lemma identify : ν = beta D := by
  have : ν.IsMulRightInvariant := by
    constructor
    intro x
    ext s hs
    rw [Measure.map_apply (measurable_mul_const _) hs]
    refine le_antisymm (h.right_le hu hv x hs) ?_
    have hr := h.right_le hu hv x⁻¹ (hs.preimage (measurable_mul_const x))
    have : (· * x⁻¹) ⁻¹' ((· * x) ⁻¹' s) = s := by ext; simp
    rwa [this] at hr
  have hi : ν.inv = beta D := by
    apply eq_beta
    rw [← beta_center, ← h.center_eq hu hv, Measure.inv_apply]
    congr 1; ext x
    change tau D x⁻¹ ∈ Icc _ _ ↔ tau D x ∈ Icc _ _
    rw [tau_inv]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simpa using congrArg Measure.inv hi

end

public theorem tendsto_translate {f : D → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun a => ∫ u, f (a⁻¹ * u) ∂m) (comap (tau D) atTop)
      (𝓝 (∫ u, f u ∂beta D)) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  obtain ⟨ν,hfc,hv⟩ := exists_vague_ultra (s := shift m) u (by
    intro K hK
    obtain ⟨C,hC,h⟩ := h.locBound K hK
    exact ⟨C,hC,h.filter_mono hu⟩)
  rw [← h.identify hu hv]
  apply (hv f hf hc).congr
  intro a
  rw [shift, mapOrZero_eq_map (measurable_const_mul _).aemeasurable]
  exact integral_map (measurable_const_mul _).aemeasurable hf.aestronglyMeasurable

end Translates

variable {D : ClosedSubgroup (TimeGroup G)} {p : ℝ} {μ : Measure (TimeGroup G)}
    (h : GoodContact D μ)

include h

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] in
public lemma preserving_subtype : MeasurePreserving (Subtype.val : D → _) (μ.comap Subtype.val) μ :=
  h.preserving_subtype

omit [IsTopologicalGroup G] [T2Space G] [CompactSpace G] in
public theorem translates (hp : HasPeriod D p)
    (hm : (μ.map (fun z => z.1.toAdd)).restrict (Ioi 0) = positiveMarginal p) :
    Translates D p (μ.comap Subtype.val) := by
  have hc : IsClosed (D : Set (TimeGroup G)) := D.isClosed'
  have he := MeasurableEmbedding.subtype_coe hc.measurableSet
  refine ⟨hp, ?_, ?_, ?_⟩
  · erw [← (preserving_subtype h).map_eq,
      Measure.map_map continuous_fst.toAdd.measurable he.measurable] at hm
    exact hm
  · intro x hx
    apply (Measure.mem_support_iff_forall x).mp
    have hs : (x : TimeGroup G) ∈ μ.support :=
      (h.support (fun e => hx (Subtype.ext e))).mpr x.property
    erw [← (preserving_subtype h).map_eq,
      GoodContact.support_map _ hc.isClosedEmbedding_subtypeVal.isProperMap] at hs
    obtain ⟨y,hy,e⟩ := hs
    have : y = x := Subtype.ext e
    rwa [this] at hy
  · intro I J r hi hj hi1 hj1 hij1 hr
    have ho {S : Set D} (h : 1 ∉ S) : 1 ∉ Subtype.val '' S := by
      rintro ⟨y,hy,e⟩
      have : y = 1 := Subtype.ext e
      exact h (this ▸ hy)
    have heq : Subtype.val '' (I * J) = Subtype.val '' I * Subtype.val '' J :=
      image_mul (D : Subgroup (TimeGroup G)).subtype
    erw [he.comap_apply, he.comap_apply, he.comap_apply, heq]
    exact h.triangle (hi.image continuous_subtype_val) (hj.image continuous_subtype_val)
      (ho hi1) (ho hj1) (by erw [← heq]; exact ho hij1) (by rintro _ ⟨x,hx,rfl⟩; exact hr x hx)

end OAI.NumberTheory.Langlands.FundamentalCurve.Contact

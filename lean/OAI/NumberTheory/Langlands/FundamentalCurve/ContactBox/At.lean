module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBoxes.Boxes
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Factory

/-! Boxes for places. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Set Function _root_.MeasureTheory Filter TimeGroup _root_.Topology

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K]

def physical [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    {D : ClosedSubgroup (TimeGroup K)} {μ : Measure (TimeGroup K)}
    (h : GoodContact D μ) {p : ℝ} (hp : HasPeriod D p) : Site K where
  D := D
  vol := (beta D).map Subtype.val
  lam := μ
  period := p
  period_nonneg := hp.nonneg
  local_vol := by
    constructor
    intro s hs
    have hc : IsClosed (D : Set (TimeGroup K)) := D.isClosed'
    rw [Measure.map_apply measurable_subtype_coe hs.measurableSet]
    have hcp : IsCompact ((Subtype.val : D → _) ⁻¹' s) := (hc.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hs)
    exact hcp.measure_lt_top
  ae_vol := by
    have hoc : MeasurableSet (D : Set (TimeGroup K)) := D.isClosed'.measurableSet
    exact (ae_map_iff measurable_subtype_coe.aemeasurable hoc).mpr (.of_forall Subtype.property)
  good := h

variable [GalCompact K] [Stabilizers K] [HasContact K] (x : PlacePt K)

def here : Site K := physical x.good_contact x.hasPeriod

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [T2Space G]

def projected (q : K →ₜ* G) :
    letI := x.setupOn q
    Outlet (here x) (x.DOn q) := by
  letI := x.setupOn q
  refine
    { π := x.toDOn q
      proper := isProperMap_of_comp_of_t2 (x.toDOn q).continuous
        (continuous_tau _) (proper_tau _)
      surj := x.surjective_toDOn q
      time_eq := fun _ => rfl
      period_eq := rfl
      toll := ?_
      depth := ?_ }
  · intro f hf _ F e
    change (∫ z, F z ∂(beta x.D).map Subtype.val) = ∫ d, f d ∂(x.setupOn q).vol
    rw [← (x.setupOn_vol q).map_eq,
      integral_map measurable_subtype_coe.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map (x.setupOn_vol q).measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall e)
  · intro f hf _ ha F e _
    change (∫ z, F z ∂x.contact) = ∫ d, f d ∂(x.setupOn q).lam
    rw [← x.preserving_lam.map_eq, x.setupOn_lam,
      integral_map measurable_subtype_coe.aemeasurable F.continuous.aestronglyMeasurable,
      integral_mapOffOne (by fun_prop) hf.aestronglyMeasurable (image_eq_zero_of_notMem_tsupport ha)]
    exact integral_congr_ae (.of_forall e)

/-- Production suffices for all projected levels. -/
theorem contactBoxes
    (h : ∀ x : PlacePt K, ∃ F : Factory (here x), F.Sound) :
    ContactBoxes K where
  exists_boxes x _ _ _ _ _ _ q := by
    obtain ⟨F,H⟩ := h x
    let := x.setupOn q
    exact ⟨_,F.goodBoxFamily (projected x q) H⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

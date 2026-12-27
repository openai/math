module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Time
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod

/-! Additional integration API on ℝ × G. -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P2.TimeType

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]


variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H]

lemma measurePreserving_haarProb (φ : G →* H) (hφ : Continuous φ)
    (hs : Function.Surjective φ) :
    MeasurePreserving φ (haarProb G) (haarProb H) :=
  MonoidHom.measurePreserving hφ hs (by simp)

lemma measurePreserving_map (φ : G →* H) (hφ : Continuous φ)
    (hs : Function.Surjective φ) : MeasurePreserving (map φ) volume volume :=
  measurePreserving_homeo_symm.comp (((MeasurePreserving.id volume).prod
    (measurePreserving_haarProb φ hφ hs)).comp measurePreserving_homeo)

instance : Measure.IsMulRightInvariant (haarProb G) where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure ((haarProb G).map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).mpr inferInstance
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure ..

instance : Measure.IsInvInvariant (haarProb G) := by
  constructor
  have : IsProbabilityMeasure (haarProb G).inv :=
    (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).mpr inferInstance
  have : Measure.IsHaarMeasure (haarProb G).inv := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (haarProb G).inv _


local notation "dz" => (volume : Measure (TimeType G))

instance : IsFiniteMeasureOnCompacts dz where
  lt_top_of_isCompact K hK := by
    rw [← measurePreserving_homeo_symm.map_eq, homeo.symm.measurableEmbedding.map_apply]
    exact (homeo.symm.isCompact_preimage.mpr hK).measure_lt_top

instance : Measure.IsOpenPosMeasure dz where
  open_pos U hU hn := by
    rw [← measurePreserving_homeo_symm.map_eq, homeo.symm.measurableEmbedding.map_apply]
    exact ((hU.preimage homeo.symm.continuous).measure_pos _
      (homeo.symm.surjective.nonempty_preimage.mpr hn)).ne'

instance : Measure.IsMulLeftInvariant dz where
  map_mul_left_eq_self z := (measurePreserving_homeo_symm.comp
    (((measurePreserving_add_left volume z.t).prod
      (measurePreserving_mul_left (haarProb G) z.g)).comp measurePreserving_homeo)).map_eq

instance : Measure.IsHaarMeasure dz := ⟨⟩

instance : Measure.IsMulRightInvariant dz where
  map_mul_right_eq_self z := (measurePreserving_homeo_symm.comp
    (((measurePreserving_add_right volume z.t).prod
      (measurePreserving_mul_right (haarProb G) z.g)).comp measurePreserving_homeo)).map_eq

instance : Measure.IsInvInvariant dz := by
  constructor
  exact (measurePreserving_homeo_symm.comp
    (((Measure.measurePreserving_neg volume).prod
      (Measure.measurePreserving_inv (haarProb G))).comp measurePreserving_homeo)).map_eq


lemma measurePreserving_t : MeasurePreserving t dz volume :=
  measurePreserving_fst.comp measurePreserving_homeo

lemma measure_box (s : Set ℝ) (A : Set G) :
    dz {z | z.t ∈ s ∧ z.g ∈ A} = volume s * haarProb G A :=
  (measurePreserving_homeo.measure_preimage_emb homeo.measurableEmbedding (s ×ˢ A)).trans
    (Measure.prod_prod ..)

@[simp] lemma haarProb_real_singleton [Finite G] [T2Space G] (g : G) :
    (haarProb G).real {g} = (Nat.card G : ℝ)⁻¹ := by
  let := Fintype.ofFinite G
  have he (x : G) : (haarProb G).real {x} = (haarProb G).real {1} :=
    congrArg ENNReal.toReal (Measure.haar_singleton (haarProb G) x)
  have h := integral_fintype (integrable_const (μ := haarProb G) (1:ℝ))
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  simp_rw [fun x => (he x).trans (he g).symm] at h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ←Nat.card_eq_fintype_card] at h
  exact eq_inv_of_mul_eq_one_left ((mul_comm ..).trans h.symm)


instance : SigmaFinite dz := measurePreserving_t.sigmaFinite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma integral_homeo (f : TimeType G → E) :
    ∫ z, f z = ∫ x : ℝ × G, f ⟨x.1,x.2⟩ ∂volume.prod (haarProb G) :=
  (measurePreserving_homeo_symm.integral_comp homeo.symm.measurableEmbedding f).symm

omit [NormedSpace ℝ E] in
lemma integrable_homeo {f : TimeType G → E} :
    Integrable (fun x : ℝ × G => f ⟨x.1,x.2⟩) (volume.prod (haarProb G)) ↔ Integrable f :=
  measurePreserving_homeo_symm.integrable_comp_emb homeo.symm.measurableEmbedding

lemma integral_eq {f : TimeType G → E} (hf : Integrable f) :
    ∫ z, f z = ∫ g, ∫ t, f ⟨t,g⟩ ∂volume ∂(haarProb G) :=
  (integral_homeo f).trans (integral_prod_symm _ (integrable_homeo.mpr hf))

lemma integral_eq_sum [CompleteSpace E] [Fintype G] [T2Space G]
    {f : TimeType G → E} (hf : Integrable f) :
    ∫ z, f z = (Fintype.card G : ℝ)⁻¹ • ∑ g, ∫ t, f ⟨t,g⟩ := by
  rw [integral_eq hf, integral_fintype, Finset.smul_sum]
  · simp [Nat.card_eq_fintype_card]
  · exact (integrable_homeo.mpr hf).integral_prod_right



omit [NormedSpace ℝ E] in
lemma integrable_iff_finite [Finite G] [T2Space G] {f : TimeType G → E} :
    Integrable f ↔ ∀ g, Integrable (fun t => f ⟨t,g⟩) := by
  classical
  let := Fintype.ofFinite G
  constructor
  · intro hf g
    exact (ae_iff_of_countable.mp (integrable_homeo.mpr hf).prod_left_ae) g
      ((isOpen_discrete _).measure_pos (haarProb G) (Set.singleton_nonempty g)).ne'
  · intro hf
    let f' (i : G) : TimeType G → E :=
      (g ⁻¹' {i}).indicator (fun z => f ⟨z.t,i⟩)
    have he : f = fun z => ∑ i, f' i z := by
      funext z
      symm
      simp [f', Set.indicator]
    rw [he]
    exact integrable_finsetSum _ fun i _ =>
      (measurePreserving_t.integrable_comp_of_integrable (hf i)).indicator
        (continuous_g.measurable (measurableSet_singleton i))

end BSD.P2.TimeType

end OAI.NumberTheory.BirchSwinnertonDyer

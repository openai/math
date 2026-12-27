module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteImpl
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesBasic

/-! Absolute place measure: uniqueness and fibre API. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory
open scoped ENNReal

namespace AbsPlace

open MeasurableSpace

instance : SecondCountableTopology AbsPlace :=
  isEmbedding_res.secondCountableTopology

lemma measurable_eq_comap :
    (inferInstance : MeasurableSpace AbsPlace) = .comap res inferInstance := by
  rw [BorelSpace.measurable_eq (α := (F : Level) → Place F)]
  exact borel_comap

/-- The π-system of sets at single levels. -/
def cylinders : Set (Set AbsPlace) :=
  {s | ∃ (F : Level) (u : Set (Place F)), {x : AbsPlace | x.res F ∈ u} = s}

lemma measurable_eq_generateFrom :
    (inferInstance : MeasurableSpace AbsPlace) = generateFrom cylinders := by
  apply le_antisymm
  · rw [measurable_eq_comap]
    let : MeasurableSpace AbsPlace := generateFrom cylinders
    rw [← measurable_iff_comap_le, measurable_pi_iff]
    exact fun F u _ => .basic _ ⟨F,u,rfl⟩
  · apply generateFrom_le
    rintro _ ⟨F,u,rfl⟩
    exact (continuous_res F).measurable (MeasurableSet.of_discrete (s := u))

lemma isPiSystem_cylinders : IsPiSystem cylinders := by
  rintro _ ⟨F,u,rfl⟩ _ ⟨L,t,rfl⟩ -
  refine ⟨F ⊔ L, Level.below le_sup_left ⁻¹' u ∩ Level.below le_sup_right ⁻¹' t, ?_⟩
  ext; simp

/-- Characterization by place cell masses alone. -/
lemma μ_unique (ν : Measure AbsPlace)
    (h : ∀ (F : Level) (w : Place F),
      ν {x | x.res F = w} = ENNReal.ofReal (F.mass w)) :
    μ = ν := by
  obtain ⟨F⟩ := (inferInstance : Nonempty Level)
  let T := Set.range fun w : Place F => {x : AbsPlace | x.res F = w}
  refine Measure.ext_of_generateFrom_of_cover_subset (T := T) measurable_eq_generateFrom
    isPiSystem_cylinders ?_ (Set.countable_range _) ?_ ?_ ?_
  · rintro _ ⟨w,rfl⟩; exact ⟨F,{w},rfl⟩
  · exact Set.eq_univ_of_forall fun x => ⟨_, ⟨x.res F,rfl⟩, rfl⟩
  · rintro _ ⟨w,rfl⟩
    rw [measure_res]
    exact ENNReal.ofReal_ne_top
  · rintro _ ⟨L,t,rfl⟩
    let f (x : AbsPlace) := x.res L
    have m : Measurable f := (continuous_res L).measurable
    have he : μ.map f = ν.map f := Measure.ext_of_singleton fun w => by
      rw [Measure.map_apply m (.singleton w), Measure.map_apply m (.singleton w)]
      exact (measure_res L w).trans (h L w).symm
    change μ (f ⁻¹' t) = ν (f ⁻¹' t)
    have ht : MeasurableSet t := .of_discrete
    rw [← Measure.map_apply m ht, he, Measure.map_apply m ht]

lemma μ_eq_sum :
    μ = Measure.sum fun v => (PlaceOver.μ v).map Subtype.val :=
  μ_unique _ AbsoluteImpl.spec.measure_res

lemma μ_apply (s : Set AbsPlace) :
    μ s = ∑' v, PlaceOver.μ v (Subtype.val ⁻¹' s) := by
  rw [μ_eq_sum]; exact AbsoluteImpl.mass_apply s

lemma μ_subset_base {v : Place ℚ} {s : Set AbsPlace} (hs : s ⊆ {x | x.base = v}) :
    μ s = PlaceOver.μ v (Subtype.val ⁻¹' s) := by
  rw [μ_eq_sum]; exact AbsoluteImpl.mass_subset_base hs

lemma restrict_base (v : Place ℚ) :
    μ.restrict {x | x.base = v} = (PlaceOver.μ v).map Subtype.val := by
  ext s hs
  rw [Measure.restrict_apply hs, μ_subset_base Set.inter_subset_right,
    Measure.map_apply measurable_subtype_coe hs]
  congr 1
  ext x; exact and_iff_left x.property

instance : SMulInvariantMeasure GQ _ μ where
  measure_preimage_smul g s _ := by
    rw [μ_apply, μ_apply]
    exact tsum_congr fun v => measure_preimage_smul (PlaceOver.μ v) g (Subtype.val ⁻¹' s)

instance : IsLocallyFiniteMeasure μ where
  finiteAtNhds x :=
    ⟨_, (isClopen_base x.base).isOpen.mem_nhds rfl, by rw [measure_base]; simp⟩

instance : μ.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x,hx⟩ := hne
    rw [μ_apply]
    have hpos := (hU.preimage continuous_subtype_val).measure_pos
      (PlaceOver.μ x.base) ⟨⟨x,rfl⟩,hx⟩
    exact (hpos.trans_le (ENNReal.le_tsum
      (f := fun v => PlaceOver.μ v (Subtype.val ⁻¹' U)) x.base)).ne'

end AbsPlace

namespace PlaceOver

lemma measurePreserving_val (v : Place ℚ) :
    MeasurePreserving Subtype.val (μ v) (AbsPlace.μ.restrict {x | x.base = v}) :=
  ⟨measurable_subtype_coe,(AbsPlace.restrict_base v).symm⟩

lemma measure_val {v : Place ℚ} (s : Set (PlaceOver v)) :
    AbsPlace.μ (Subtype.val '' s) = μ v s := by
  have h : Subtype.val '' s ⊆ {x | x.base = v} := by rintro _ ⟨x,-,rfl⟩; exact x.2
  rw [AbsPlace.μ_subset_base h, Set.preimage_image_eq _ Subtype.val_injective]

lemma μ_eq_comap (v : Place ℚ) :
    μ v = AbsPlace.μ.comap Subtype.val := by
  ext s _
  rw [(measurableEmbedding_val v).comap_apply, measure_val]

end PlaceOver

namespace AbsPlace

variable {E : Type*} [NormedAddCommGroup E]

lemma integrable_iff {f : AbsPlace → E} :
    Integrable f μ ↔
      (∀ v, Integrable (fun x => f x.val) (PlaceOver.μ v)) ∧
      Summable (fun v => ∫ x, ‖f x.val‖ ∂PlaceOver.μ v) := by
  rw [μ_eq_sum, integrable_sum_measure_iff]
  simp_rw [(PlaceOver.measurableEmbedding_val _).integrable_map_iff,
    (PlaceOver.measurableEmbedding_val _).integral_map]
  rfl

variable [NormedSpace ℝ E]

lemma integral_eq_tsum {f : AbsPlace → E} (h : Integrable f μ) :
    ∫ x, f x ∂μ = ∑' v, ∫ x, f x.val ∂PlaceOver.μ v := by
  rw [μ_eq_sum] at h ⊢
  rw [integral_sum_measure h]
  exact tsum_congr fun v => (PlaceOver.measurableEmbedding_val v).integral_map _

lemma integral_base (v : Place ℚ) (f : AbsPlace → E) :
    ∫ x in {x | x.base = v}, f x ∂μ = ∫ x, f x.val ∂PlaceOver.μ v :=
  ((PlaceOver.measurePreserving_val v).integral_comp (PlaceOver.measurableEmbedding_val v) f).symm

end AbsPlace
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

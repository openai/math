module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.AbsoluteAction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Degree
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeType.TimeHaar

/-! Mass on absolute places via Haar measure. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open MeasureTheory
open scoped ENNReal

variable {F : Level}

namespace Level

lemma mass_smul (g : F.G) (v : Place F) : F.mass (g • v) = F.mass v := by
  rw [mass, mass, Place.localDegree_smul]

lemma mass_eq {v v' : Place F} (h : v.below ℚ = v'.below ℚ) : F.mass v = F.mass v' := by
  obtain ⟨g,rfl⟩ := Place.exists_smul_eq h
  rw [mass_smul]

lemma sum_mass_base (F : Level) (v : Place ℚ) :
    ∑ w : {w : Place F // w.below ℚ = v}, F.mass w.1 = 1 := by
  simp_rw [mass, ← Place.relDegree_rat]
  rw [← Finset.sum_div, ← Nat.cast_sum, v.sum_relDegree F]
  exact div_self (by exact_mod_cast F.degree_pos.ne')

lemma mass_eq_card (v : Place F) :
    F.mass v = (Nat.card {w : Place F // w.below ℚ = v.below ℚ} : ℝ)⁻¹ := by
  let W := {w : Place F // w.below ℚ = v.below ℚ}
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  exact (Finset.sum_congr rfl (fun (w : W) _ => mass_eq w.property.symm)).trans
    (F.sum_mass_base (v.below ℚ))

lemma mass_le_one (v : Place F) : F.mass v ≤ 1 := by
  rw [mass_eq_card]
  apply inv_le_one_of_one_le₀
  exact_mod_cast (Nat.card_pos (α := {w : Place F // w.below ℚ = v.below ℚ}))

end Level

namespace PlaceOver

/-- Probability measure on the places above a rational place. -/
def μ (v : Place ℚ) : Measure (PlaceOver v) :=
  (TimeType.haarProb GQ).map (· • origin v)

variable {v : Place ℚ}

lemma measurePreserving_origin (v : Place ℚ) :
    MeasurePreserving (· • origin v) (TimeType.haarProb GQ) (μ v) :=
  ⟨(continuous_id'.smul continuous_const).measurable,rfl⟩

instance : IsProbabilityMeasure (μ v) :=
  (Measure.isProbabilityMeasure_map_iff (measurePreserving_origin v).measurable.aemeasurable).mpr inferInstance

instance : SMulInvariantMeasure GQ _ (μ v) where
  measure_preimage_smul g _ hs :=
    ((measurePreserving_origin v).of_semiconj (measurePreserving_mul_left _ g)
      (fun _ => mul_smul g _ (origin v)) (measurable_const_smul g)).measure_preimage hs.nullMeasurableSet

lemma measurePreserving (x : PlaceOver v) :
    MeasurePreserving (· • x) (TimeType.haarProb GQ) (μ v) := by
  obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq GQ (origin v) x
  simpa only [Function.comp_def, mul_smul] using
    (measurePreserving_origin v).comp (measurePreserving_mul_right _ g)

instance : (μ v).IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨x,hx⟩ := hne
    rw [← (measurePreserving x).measure_preimage hU.measurableSet.nullMeasurableSet]
    exact ((hU.preimage (continuous_id'.smul continuous_const)).measure_pos _
      ⟨1,show (1 : GQ) • x ∈ U by rwa [one_smul]⟩).ne'

lemma measureReal_res {w : Place F} (hw : w.below ℚ = v) :
    (μ v).real {x | x.val.res F = w} = F.mass w := by
  let W := {u : Place F // u.below ℚ = v}
  let S (u : W) := {x : PlaceOver v | x.val.res F = u.val}
  have hd : Pairwise (Function.onFun Disjoint S) :=
    fun _ _ h => Set.disjoint_left.mpr fun _ hx hx' => h (Subtype.ext (hx.symm.trans hx'))
  have hm (u : W) : MeasurableSet (S u) :=
    measurable_subtype_coe (AbsPlace.isClopen_res F u.1).isOpen.measurableSet
  have hun : ⋃ u, S u = Set.univ := Set.eq_univ_of_forall fun x =>
    Set.mem_iUnion.mpr ⟨⟨_, (x.1.below F).trans x.2⟩,rfl⟩
  rw [Level.mass_eq_card, hw, Nat.card_eq_fintype_card]
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← probReal_univ (μ := μ v), ← hun, measureReal_iUnion_fintype hd hm]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨g,hg⟩ := Place.exists_smul_eq (hw.trans u.property.symm)
  obtain ⟨σ,rfl⟩ := F.surjective_res g
  have e : {x : PlaceOver v | x.val.res F = w} = (σ • ·) ⁻¹' S u := by
    ext x
    simp [S, ← hg]
  rw [e, measureReal_def, measureReal_def, measure_preimage_smul]

lemma measure_res {w : Place F} (hw : w.below ℚ = v) :
    μ v {x | x.val.res F = w} = ENNReal.ofReal (F.mass w) := by
  rw [← measureReal_res hw, ofReal_measureReal]

lemma measurableEmbedding_val (v : Place ℚ) :
    MeasurableEmbedding (Subtype.val : PlaceOver v → _) :=
  MeasurableEmbedding.subtype_coe (AbsPlace.isClopen_base v).isOpen.measurableSet

end PlaceOver

namespace AbsPlace.AbsoluteImpl

lemma finite_base (F : Level) (v : Place ℚ) :
    {w : Place F | w.below ℚ = v}.Finite :=
  Set.finite_coe_iff.mp (inferInstance : Finite {w : Place F // w.below ℚ = v})

def mass : Measure AbsPlace :=
  Measure.sum fun v => (PlaceOver.μ v).map Subtype.val

lemma mass_apply (s : Set AbsPlace) :
    mass s = ∑' v, PlaceOver.μ v (Subtype.val ⁻¹' s) := by
  rw [mass, Measure.sum_apply_of_countable]
  exact tsum_congr fun v => (PlaceOver.measurableEmbedding_val v).map_apply _ _

lemma mass_subset_base {v : Place ℚ} {s : Set AbsPlace} (hs : s ⊆ {x | x.base = v}) :
    mass s = PlaceOver.μ v (Subtype.val ⁻¹' s) := by
  rw [mass_apply, tsum_eq_single v]
  intro w hw
  have e : (Subtype.val ⁻¹' s : Set (PlaceOver w)) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => hw (x.2.symm.trans (hs hx))
  rw [e, measure_empty]

lemma spec : MassSpec mass where
  measure_base v := by
    have e : (Subtype.val ⁻¹' {x | x.base = v} : Set (PlaceOver v)) = Set.univ :=
      Set.eq_univ_of_forall fun x => x.2
    rw [mass_subset_base Set.Subset.rfl, e, measure_univ]
  measure_res F w := by
    have hs : {x : AbsPlace | x.res F = w} ⊆ {x | x.base = w.below ℚ} := by
      rintro x (rfl : x.res F = w)
      exact (x.below F).symm
    rw [mass_subset_base hs]
    exact PlaceOver.measure_res rfl

lemma massSpec : MassSpec μ := by
  have hex : ∃ ν, MassSpec ν := ⟨_,spec⟩
  rw [μ, _root_.dite_eq_left hex]
  exact hex.choose_spec

end AbsPlace.AbsoluteImpl
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

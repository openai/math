module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TimeCell.CellsGeo

/-! Time cell measures. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace BSD.P2
lemma Level.measure_fiber (F : Level) (g : F.G) :
    TimeType.haarProb GQ (F.res ⁻¹' {g}) = (F.degree : ℝ≥0∞)⁻¹ := by
  let f : F.G → Set GQ := fun x => F.res ⁻¹' {x}
  let μ := TimeType.haarProb GQ
  have const (x) : μ (f x) = μ (f g) := by
    obtain ⟨h,hh⟩ := F.surjective_res (g*x⁻¹)
    rw [← measure_preimage_mul μ h (f g)]
    congr 1
    ext y
    change F.res y = x ↔ F.res (h*y) = g
    rw [map_mul, hh, mul_assoc, mul_eq_left, inv_mul_eq_one]
    exact eq_comm
  have hunion : (⋃ x, f x) = univ := eq_univ_of_forall fun y =>
    mem_iUnion.mpr ⟨F.res y, rfl⟩
  have hd : Pairwise (Function.onFun Disjoint f) := by
    intro x y h
    exact Set.disjoint_left.mpr fun z hz hz' =>
      h ((show F.res z = x from hz).symm.trans hz')
  have hm (x) : MeasurableSet (f x) := (measurableSet_singleton x).preimage F.continuous_res.measurable
  have h : ∑ x, μ (f x) = 1 := by
    suffices ∑' x, μ (f x) = 1 by simpa only [tsum_fintype]
    rw [← measure_iUnion hd hm, hunion, measure_univ]
  rw [Finset.sum_congr rfl (fun x _ => const x), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, F.card_G, nsmul_eq_mul] at h
  rw [mul_comm] at h
  exact ENNReal.eq_inv_of_mul_eq_one_left h


namespace TimeCell
variable (c : TimeCell)

lemma measure_band (s : Set ℝ) : volume (c.band s) = volume s / c.F.degree := by
  rw [band_eq_preimage, TimeType.measurePreserving_homeo.measure_preimage_emb
      TimeType.homeo.toMeasurableEquiv.measurableEmbedding,
      Measure.prod_prod, fiber, c.F.measure_fiber, div_eq_mul_inv]

lemma measure_set : volume c.set = ENNReal.ofReal c.mass := by
  rw [set_eq_band, measure_band, Real.volume_Ico, mass, dur,
    ENNReal.ofReal_div_of_pos (by exact_mod_cast c.F.degree_pos), ENNReal.ofReal_natCast]

lemma volumeReal_set : volume.real c.set = c.mass := by
  rw [measureReal_def, measure_set, ENNReal.toReal_ofReal c.mass_pos.le]


lemma measure_pos : 0 < volume c.set := by
  rw [measure_set]; exact ENNReal.ofReal_pos.mpr c.mass_pos

lemma measure_lt_top : volume c.set < ∞ := by rw [measure_set]; exact ENNReal.ofReal_lt_top

lemma measure_closure_set : volume (closure c.set) = volume c.set := by
  rw [closure_set, set_eq_band, measure_band, measure_band, Real.volume_Icc, Real.volume_Ico]

lemma measure_interior_set : volume (interior c.set) = volume c.set := by
  rw [interior_set, set_eq_band, measure_band, measure_band, Real.volume_Ioo, Real.volume_Ico]


lemma closure_ae_eq : closure c.set =ᵐ[volume] c.set :=
  (ae_eq_of_subset_of_measure_ge subset_closure c.measure_closure_set.le
    c.measurableSet_set.nullMeasurableSet
    (c.measure_closure_set.trans_lt c.measure_lt_top).ne).symm

lemma interior_ae_eq : interior c.set =ᵐ[volume] c.set :=
  ae_eq_of_subset_of_measure_ge interior_subset c.measure_interior_set.ge
    isOpen_interior.measurableSet.nullMeasurableSet c.measure_lt_top.ne

lemma Refines.mass_le {c d : TimeCell} (h : c.Refines d) : c.mass ≤ d.mass := by
  rw [← c.volumeReal_set, ← d.volumeReal_set]
  exact measureReal_mono h.subset d.measure_lt_top.ne

lemma sum_mass {t : Finset TimeCell} (hd : (t : Set TimeCell).PairwiseDisjoint TimeCell.set)
    (ht : (⋃ d ∈ t, d.set) = c.set) :
    ∑ d ∈ t, d.mass = c.mass := by
  simp_rw [← volumeReal_set]
  rw [← ht, measureReal_biUnion_finset hd (fun d _ => d.measurableSet_set)
    (fun d _ => d.measure_lt_top.ne)]


lemma map_t_band (s : Set ℝ) :
    (volume.restrict (c.band s)).map TimeType.t =
      (c.F.degree : ℝ≥0∞)⁻¹ • volume.restrict s := by
  ext t ht
  rw [Measure.map_apply TimeType.continuous_t.measurable ht,
    Measure.restrict_apply (ht.preimage TimeType.continuous_t.measurable),
    Measure.smul_apply, Measure.restrict_apply ht]
  have : TimeType.t ⁻¹' t ∩ c.band s = c.band (t ∩ s) := by
    ext z; simp [mem_band, and_assoc]
  rw [this, measure_band, smul_eq_mul, div_eq_mul_inv, mul_comm]

lemma integral_band {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set ℝ}
    {f : ℝ → E} (hf : AEStronglyMeasurable f (volume.restrict s)) :
    (∫ z in c.band s, f z.t) = (c.F.degree : ℝ)⁻¹ • ∫ t in s, f t := by
  rw [← integral_map TimeType.continuous_t.measurable.aemeasurable, map_t_band,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [map_t_band]; exact hf.smul_measure _

end TimeCell
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

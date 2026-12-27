module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.DirBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Torus

/-! # Torus Dirichlet density
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS
open Set Filter Topology Metric
open MeasureTheory
open scoped NNReal ENNReal Real

namespace Torus

private lemma lift_exists :
    ∃ b : Torus → ℂ, MeasurePreserving b volume (volume.restrict (square 0 0)) ∧
    ∀ x, proj (b x) = x := by
  let u := square 0 0
  have hu := measurable_square 0 0
  have h := proj_bij 0 0
  have hm := mp_proj 0 0
  choose b hb he using (fun x ↦ h.surjOn (mem_univ x))
  have hleft : LeftInvOn b proj u := fun z hz ↦ h.injOn (hb _) hz (he _)
  have hb' : Measurable b := by
    intro t ht
    have hu' : b ⁻¹' t = proj '' (u ∩ t) := by
      ext x
      refine ⟨fun hx ↦ ⟨_,⟨hb _,hx⟩,he x⟩,?_⟩
      rintro ⟨z,⟨hz,ht⟩,rfl⟩
      simpa [hleft hz]
    rw [hu']
    exact ÉtOn.measurable_image (fun z _ ↦ ét_proj z) (hu.inter ht)
  refine ⟨b,⟨hb',?_⟩,he⟩
  rw [← hm.map_eq,Measure.map_map hb' hm.measurable,
    Measure.map_congr (f:=b ∘ proj) (g:=id) ((ae_restrict_mem hu).mono fun _ hz ↦ hleft hz),Measure.map_id]


variable {M : Type*} [MetricSpace M] (f : Torus → M)

lemma speed_proj (z v : ℂ) :
    speed (f ∘ chart (proj z)) 0 v = speed (f ∘ proj) z v := by simp [speed,proj_add]

lemma dirDensity_proj (z : ℂ) :
    dirDensity (f ∘ chart (proj z)) 0 = dirDensity (f ∘ proj) z := by
  simp only [dirDensity,speed_proj]

lemma ae_hasSpeed_chart : ∀ᵐ t : Torus, NiceAt f t → HasSpeed (f ∘ chart t) 0 := by
  obtain ⟨b,hb,he⟩ := lift_exists
  filter_upwards [hb.quasiMeasurePreserving.ae (ae_restrict_of_ae (ae_hasSpeed (f ∘ proj)))] with t ht
  rw [← he t]
  intro hf
  have hs := ht ((hf.comp (ét_proj _).holAt).lipAt)
  intro u v
  rw [speed_proj]
  simpa [proj_add] using hs u v

lemma dirDensity_total (hf : ∀ x, NiceAt f x) :
    Integrable (fun t ↦ dirDensity (f ∘ chart t) 0) ∧
    ((dir M).mass f).real univ = ∫ t, dirDensity (f ∘ chart t) 0 := by
  obtain ⟨b,hb,he⟩ := lift_exists
  have hu := measurable_square 0 0
  have hm := ((dir M).ét (fun z _ ↦ ét_proj z) (proj_bij 0 0).injOn f hu).symm
  rw [(proj_bij 0 0).image_eq] at hm

  have hfl : ∀ z ∈ square 0 0, LipAt (f ∘ proj) z :=
    fun z _ ↦ ((hf _).comp (ét_proj z).holAt).lipAt
  have hi := integrable_dirDensity hu hfl (by
    rw [hm]
    exact dir_mass_lt_top isCompact_univ (fun x _ ↦ hf x))
  have eqn t : dirDensity (f ∘ chart t) 0 = dirDensity (f ∘ proj) (b t) := by
    rw [← dirDensity_proj,he]
  simp only [eqn]
  constructor
  · exact (hb.integrable_comp hi.integrable.aestronglyMeasurable).mpr hi
  · rw [measureReal_def,← hm,← measureReal_def,dir_mass_real hu hfl,← hb.map_eq]
    exact integral_map hb.measurable.aemeasurable (by rw [hb.map_eq]; exact hi.integrable.aestronglyMeasurable)

end Torus
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS

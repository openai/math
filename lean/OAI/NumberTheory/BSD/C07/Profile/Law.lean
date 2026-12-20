module

public import OAI.NumberTheory.BSD.C07.Profile.LayerLaw
public import OAI.NumberTheory.BSD.C09.Wave.Profile
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OAI.NumberTheory.BSD

variable {G H : PhaseGroup}

namespace LayerLaw

theorem ae_pos (L : LayerLaw G) : ∀ᵐ x ∂L.μ, 0 < x.2 := by
  rw [ae_iff]
  have h : {x : Z G × ℝ | ¬ 0 < x.2} = Z.base ⁻¹' (univ ×ˢ Iic 0) := by
    ext x; simp [Z.base]
  rw [h, ← Measure.map_apply Z.measurable_base (MeasurableSet.univ.prod measurableSet_Iic),
    L.marginal, Measure.prod_prod, Measure.restrict_apply measurableSet_Iic]
  have h0 : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by rw [← compl_Iic, inter_compl_self]
  rw [h0, measure_empty, mul_zero]

theorem ext_region {L L' : LayerLaw G}
    (h : ∀ B : Box, L.μ.restrict (B.region G) = L'.μ.restrict (B.region G)) :
    L = L' := by
  obtain ⟨b, hb⟩ := Box.exists_nat_cover_plane
  have H (K : LayerLaw G) : K.μ.restrict (⋃ i, (b i).region G) = K.μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [K.ae_pos] with x hx
    have hx' : Z.base x ∈ (univ ×ˢ Ioi 0) := ⟨trivial, hx⟩
    rw [← hb] at hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    exact mem_iUnion.mpr ⟨i, hi⟩
  apply LayerLaw.ext
  rw [← H L, ← H L']
  exact Measure.restrict_iUnion_congr.mpr fun _ => h _

/-- Agreement on a box follows from agreement of the projections at each height. -/
theorem ext_restrict_region {μ ν : Measure (Z G × ℝ)} (B : Box)
    [IsFiniteMeasure (μ.restrict (B.region G))]
    (h : ∀ C ≤ B, C.band = B.band →
      (μ.restrict (C.region G)).map Prod.fst = (ν.restrict (C.region G)).map Prod.fst) :
    μ.restrict (B.region G) = ν.restrict (B.region G) := by
  refine Measure.ext_prod fun {F s} hF hs => ?_
  let p (K : Measure (Z G × ℝ)) : Measure ℝ :=
    ((K.restrict (B.region G)).restrict (Prod.fst ⁻¹' F)).map Prod.snd
  have app K {t : Set ℝ} (ht : MeasurableSet t) :
      p K t = K.restrict (B.region G) (F ×ˢ t) := by
    unfold p
    rw [Measure.map_apply measurable_snd ht, Measure.restrict_apply (measurable_snd ht),
      inter_comm]
    rfl
  rw [← app μ hs, ← app ν hs]
  congr 1
  have : IsFiniteMeasure (p μ) := by unfold p; infer_instance
  have hh (t : Set ℝ) (ht : MeasurableSet t) (C : Box) (hC : C ≤ B)
      (hband : C.band = B.band) (heq : Ioo 0 C.h = t ∩ Ioo 0 B.h) :
      p μ t = p ν t := by
    have H K :
        p K t = (K.restrict (C.region G)).map Prod.fst F := by
      rw [app K ht, Measure.restrict_apply (hF.prod ht), Measure.map_apply measurable_fst hF,
        Measure.restrict_apply (measurable_fst hF), Box.region, Box.region, hband, heq]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_prod, mem_preimage]
      tauto
    rw [H, H, h C hC hband]
  refine ext_of_generate_finite _ (borel_eq_generateFrom_Iio ℝ) isPiSystem_Iio ?_
    (hh _ MeasurableSet.univ B le_rfl rfl (univ_inter _).symm)
  rintro _ ⟨t, rfl⟩
  rcases le_or_gt t 0 with ht | ht
  · have hzero : (F ×ˢ Iio t) ∩ B.region G = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx => hx.2.2.1.not_ge (hx.1.2.le.trans ht)
    rw [app μ measurableSet_Iio, app ν measurableSet_Iio,
      Measure.restrict_apply (hF.prod measurableSet_Iio),
      Measure.restrict_apply (hF.prod measurableSet_Iio),
      hzero, measure_empty, measure_empty]
  · refine hh _ measurableSet_Iio ⟨B.band, min t B.h, lt_min ht B.pos⟩
      ⟨le_rfl, min_le_right ..⟩ rfl ?_
    ext x
    simp [and_left_comm]

end LayerLaw

namespace Profile

/-- Strict subgraph in label × age space. -/
def subgraph (P : Profile G) : Set (Z G × ℝ) :=
  {x | x.2 ∈ Ioo 0 (P x.1)}

variable {P Q : Profile G}

theorem mem_subgraph {x : Z G × ℝ} :
    x ∈ P.subgraph ↔ 0 < x.2 ∧ x.2 < P x.1 := Iff.rfl

theorem subgraph_subset : P.subgraph ⊆ Q.subgraph ↔ P ≤ Q := by
  constructor
  · intro h z
    by_contra! hlt
    obtain ⟨r, hr, hr'⟩ := exists_between hlt
    have hx : (z, r) ∈ Q.subgraph := h ⟨(Q.nonneg z).trans_lt hr, hr'⟩
    exact hr.asymm hx.2
  · exact fun h x hx => ⟨hx.1, hx.2.trans_le (h _)⟩

theorem subgraph_mono (h : P ≤ Q) : P.subgraph ⊆ Q.subgraph :=
  subgraph_subset.mpr h

theorem subgraph_injective : Function.Injective (subgraph (G := G)) :=
  fun _ _ h => le_antisymm (subgraph_subset.mp h.subset) (subgraph_subset.mp h.symm.subset)

variable (P Q)

theorem measurableSet_subgraph : MeasurableSet P.subgraph :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (P.measurable.comp measurable_fst))

@[simp] theorem subgraph_zero : (0 : Profile G).subgraph = ∅ := by
  ext x; simp [mem_subgraph]; exact fun h => h.le

@[simp] theorem subgraph_sup : (P ⊔ Q).subgraph = P.subgraph ∪ Q.subgraph := by
  ext x
  simp [mem_subgraph, and_or_left]

@[simp] theorem subgraph_inf : (P ⊓ Q).subgraph = P.subgraph ∩ Q.subgraph := by
  ext x
  simp [mem_subgraph]
  tauto

theorem subgraph_cut {F : Set (Z G)} (hF : MeasurableSet F) :
    (P.cut F).subgraph = P.subgraph ∩ Prod.fst ⁻¹' F := by
  ext x
  by_cases hx : x.1 ∈ F
  · simp [mem_subgraph, cut_apply P _ hF, hx]
  · simp [mem_subgraph, cut_apply P _ hF, hx]
    exact fun h => h.le

theorem subgraph_box {F : Set (Z G)} {c : ℝ}
    (hF : MeasurableSet F) (hb : Bornology.IsBounded F) (hc : 0 ≤ c) :
    (box F c).subgraph = F ×ˢ Ioo 0 c := by
  ext x
  by_cases hx : x.1 ∈ F
  · simp [mem_subgraph, box_apply _ _ hF hb, max_eq_left hc, hx]
  · simp [mem_subgraph, box_apply _ _ hF hb, max_eq_left hc, hx]
    exact fun h => h.le

end Profile

namespace Box

/-- Profile of a whole box. -/
def profile (B : Box) (G : PhaseGroup) : Profile G :=
  Profile.box (B.band.zone G) B.h

@[simp] theorem subgraph_profile (B : Box) (G : PhaseGroup) :
    (B.profile G).subgraph = B.region G :=
  Profile.subgraph_box (B.band.measurableSet_zone G) (B.band.isBounded_zone G) B.pos.le

theorem profile_mono {B C : Box} (h : B ≤ C) :
    B.profile G ≤ C.profile G := by
  rw [← Profile.subgraph_subset, subgraph_profile, subgraph_profile]
  exact region_mono h

theorem inf_profile_cases (B C : Box) (G : PhaseGroup) :
    B.profile G ⊓ C.profile G = 0 ∨
    ∃ D ≤ B, D ≤ C ∧ B.profile G ⊓ C.profile G = D.profile G := by
  rcases (B.region G ∩ C.region G).eq_empty_or_nonempty with h | h
  · left
    apply Profile.subgraph_injective
    rw [Profile.subgraph_inf, subgraph_profile, subgraph_profile, Profile.subgraph_zero, h]
  · right
    obtain ⟨D, hB, hC, hi⟩ := exists_region_inter h
    refine ⟨D, hB, hC, Profile.subgraph_injective ?_⟩
    rw [Profile.subgraph_inf, subgraph_profile, subgraph_profile, subgraph_profile, hi]

theorem profile_apply (B : Box) (z : Z G) :
    (B.profile G) z = (B.band.zone G).indicator (fun _ => B.h) z := by
  rw [profile, Profile.box_apply _ _ (B.band.measurableSet_zone G)
    (B.band.isBounded_zone G), max_eq_left B.pos.le]

theorem profile_of_mem (B : Box) {z : Z G} (hz : z ∈ B.band.zone G) :
    (B.profile G) z = B.h := by rw [profile_apply, indicator_of_mem hz]

theorem profile_of_notMem (B : Box) {z : Z G} (hz : z ∉ B.band.zone G) :
    (B.profile G) z = 0 := by rw [profile_apply, indicator_of_notMem hz]

theorem tr_profile (B : Box) (x : Z G) :
    (B.profile G).tr x = (B.shift x.t).profile G := by
  classical
  ext z
  simp [profile_apply, indicator, Band.mem_shift_zone, div_eq_mul_inv]

theorem profile_apply_le (B : Box) (z : Z G) : (B.profile G) z ≤ B.h := by
  by_cases hz : z ∈ B.band.zone G
  · exact (B.profile_of_mem hz).le
  · exact (B.profile_of_notMem hz).trans_le B.pos.le

theorem le_profile {P : Profile G} {B : Box} :
    P ≤ B.profile G ↔ P.On (B.band.zone G) ∧ ∀ z, P z ≤ B.h := by
  constructor
  · intro hp
    refine ⟨?_, fun z => (hp z).trans (B.profile_apply_le z)⟩
    intro z hz
    by_contra hz'
    exact hz (le_antisymm ((hp z).trans_eq (B.profile_of_notMem hz')) (P.nonneg z))
  · rintro ⟨h, hh⟩ z
    by_cases hz : z ∈ B.band.zone G
    · exact (hh z).trans_eq (B.profile_of_mem hz).symm
    · have hz0 : P z = 0 := by_contra fun hn => hz (h hn)
      exact hz0.trans_le ((B.profile G).nonneg z)

theorem box_le_profile {B : Box} {F : Set (Z G)} {c : ℝ} (hF : MeasurableSet F)
    (hs : F ⊆ B.band.zone G) (hc : 0 ≤ c) (hh : c ≤ B.h) :
    Profile.box F c ≤ B.profile G := by
  rw [← Profile.subgraph_subset, Profile.subgraph_box hF _ hc, subgraph_profile]
  · exact prod_mono hs (Ioo_subset_Ioo_right hh)
  · exact (B.band.isBounded_zone G).subset hs

theorem cut_profile_of_subset {B : Box} {F : Set (Z G)}
    (hF : MeasurableSet F) (hs : F ⊆ B.band.zone G) :
    (B.profile G).cut F = Profile.box F B.h := by
  apply Profile.subgraph_injective
  rw [Profile.subgraph_cut _ hF, Profile.subgraph_box hF
    ((B.band.isBounded_zone G).subset hs) B.pos.le, subgraph_profile]
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩

@[simp] theorem height_profile (B : Box) (G : PhaseGroup) : (B.profile G).height = B.h := by
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr B.band.lt
  have hz : Z.e t ∈ B.band.zone G := ht
  exact le_antisymm ((Profile.height_le _).mpr B.profile_apply_le)
    ((B.profile_of_mem hz).symm.trans_le (Profile.le_height ..))

@[simp] theorem profile_lsc (B : Box) (G : PhaseGroup) : (B.profile G).Lsc :=
  Profile.lsc_box _ (B.band.isOpen_zone G)

end Box

theorem Profile.isBounded_subgraph (P : Profile G) :
    Bornology.IsBounded P.subgraph := by
  refine (P.support_isBounded.prod (Metric.isBounded_Icc (a := 0) (b := P.height))).subset ?_
  intro x hx
  exact ⟨(hx.1.trans hx.2).ne', hx.1.le, hx.2.le.trans (P.le_height _)⟩

namespace LayerLaw

variable (L : LayerLaw G) (P Q : Profile G)

/-- Restriction to a profile's subgraph. -/
def slice : Measure (Z G × ℝ) :=
  L.μ.restrict P.subgraph

/-- Projection to labels of the slice under the profile. -/
def project : Measure (Z G) :=
  (L.slice P).map Prod.fst

/-- Mass, under the layer law. -/
def mass : ℝ := L.μ.real P.subgraph

/-- Frequency-weighted mass under the layer law. -/
def comass : ℝ := ∫ z, z.freq ∂L.project P

theorem subgraph_lt_top : L.μ P.subgraph < ∞ :=
  P.isBounded_subgraph.measure_lt_top

instance : IsFiniteMeasure (L.slice P) where
  measure_univ_lt_top := by
    rw [slice, Measure.restrict_apply_univ]
    exact L.subgraph_lt_top _

instance : IsFiniteMeasure (L.project P) := by unfold project; infer_instance

theorem project_apply {F : Set (Z G)} (hF : MeasurableSet F) :
    L.project P F = L.μ (Prod.fst ⁻¹' F ∩ P.subgraph) := by
  rw [project, Measure.map_apply measurable_fst hF, slice,
    Measure.restrict_apply (measurable_fst hF)]

theorem ofReal_mass : ENNReal.ofReal (L.mass P) = L.μ P.subgraph :=
  ENNReal.ofReal_toReal (L.subgraph_lt_top P).ne

theorem project_univ : L.project P Set.univ = L.μ P.subgraph := by
  rw [project_apply _ _ MeasurableSet.univ, preimage_univ, univ_inter]

@[simp] theorem project_real_univ : (L.project P).real Set.univ = L.mass P := by
  rw [Measure.real, project_univ]; rfl

theorem ae_project : ∀ᵐ z ∂L.project P, 0 < P z := by
  rw [ae_iff]
  change L.project P {z | 0 < P z}ᶜ = 0
  rw [project_apply _ _ (measurableSet_lt measurable_const P.measurable).compl]
  convert measure_empty (μ := L.μ)
  exact eq_empty_iff_forall_notMem.mpr fun _ h => h.1 (h.2.1.trans h.2.2)

theorem ae_project_box (B : Box) :
    ∀ᵐ z ∂L.project (B.profile G), z ∈ B.band.zone G := by
  filter_upwards [L.ae_project (B.profile G)] with z hz
  exact (Box.le_profile.mp le_rfl).1 hz.ne'

@[simp] theorem mass_nonneg : 0 ≤ L.mass P := measureReal_nonneg

@[simp] theorem comass_nonneg : 0 ≤ L.comass P := integral_nonneg Z.freq_nonneg

@[simp] theorem mass_zero : L.mass 0 = 0 := by simp [mass]

@[simp] theorem mass_box (B : Box) : L.mass (B.profile G) = B.m := by
  rw [mass, Box.subgraph_profile, Measure.real, measure_region,
    ENNReal.toReal_ofReal B.m_pos.le]

theorem slice_mono : Monotone L.slice :=
  fun _ _ h => Measure.restrict_mono (Profile.subgraph_mono h) le_rfl

theorem project_mono : Monotone L.project :=
  fun _ _ h => Measure.map_mono (L.slice_mono h) measurable_fst

theorem integrable_freq : Integrable Z.freq (L.project P) := by
  have h : IntegrableOn Z.freq (tsupport P) (L.project P) :=
    Z.continuous_freq.continuousOn.integrableOn_compact P.compact
  apply h.integrable_of_ae_notMem_eq_zero
  filter_upwards [L.ae_project P] with z hz
  exact fun h' => (h' (subset_tsupport P hz.ne')).elim

theorem mass_mono : Monotone L.mass :=
  fun _ _ h => measureReal_mono (Profile.subgraph_mono h) (L.subgraph_lt_top _).ne

theorem comass_mono : Monotone L.comass :=
  fun _ _ h => integral_mono_measure (L.project_mono h)
    (Filter.Eventually.of_forall Z.freq_nonneg) (L.integrable_freq _)

theorem mass_sup_add_mass_inf :
    L.mass (P ⊔ Q) + L.mass (P ⊓ Q) = L.mass P + L.mass Q := by
  unfold mass
  rw [Profile.subgraph_sup, Profile.subgraph_inf]
  exact measureReal_union_add_inter Q.measurableSet_subgraph
    (L.subgraph_lt_top _).ne (L.subgraph_lt_top _).ne

theorem project_cut {F : Set (Z G)} (hF : MeasurableSet F) :
    L.project (P.cut F) = (L.project P).restrict F := by
  unfold project slice
  rw [Measure.restrict_map measurable_fst hF, Measure.restrict_restrict (measurable_fst hF),
    Profile.subgraph_cut _ hF, inter_comm]

theorem mass_cut {F : Set (Z G)} (hF : MeasurableSet F) :
    L.mass (P.cut F) = (L.project P).real F := by
  rw [← project_real_univ, project_cut _ _ hF, Measure.real, Measure.restrict_apply_univ]
  rfl

theorem comass_le_of_bound {b : ℝ} (h : ∀ z, 0 < P z → z.freq ≤ b) :
    L.comass P ≤ L.mass P * b := by
  rw [← project_real_univ, ← smul_eq_mul, ← integral_const]
  exact integral_mono_ae (L.integrable_freq _) (integrable_const _)
    ((L.ae_project P).mono h)

theorem le_comass_of_bound {a : ℝ} (h : ∀ z, 0 < P z → a ≤ z.freq) :
    L.mass P * a ≤ L.comass P := by
  rw [← project_real_univ, ← smul_eq_mul, ← integral_const]
  exact integral_mono_ae (integrable_const _) (L.integrable_freq _)
    ((L.ae_project P).mono h)

theorem slice_box (B : Box) : L.slice (B.profile G) = L.μ.restrict (B.region G) := by
  rw [slice, Box.subgraph_profile]

theorem map_project_box {f : G → H} (hf : Measurable f) (B : Box) :
    (L.map f hf).project (B.profile H) =
      (L.project (B.profile G)).map (Z.remap f) := by
  rw [project, project, slice_box, slice_box]
  have hm := (Z.measurable_remap hf).prodMap (measurable_id (α := ℝ))
  simp only [map]
  rw [Measure.restrict_map hm (B.measurableSet_region H), Measure.map_map measurable_fst hm,
    Measure.map_map (Z.measurable_remap hf) measurable_fst]
  rfl

theorem ext_project_box {L L' : LayerLaw G}
    (h : ∀ B : Box, L.project (B.profile G) = L'.project (B.profile G)) :
    L = L' := by
  apply ext_region
  intro B
  have : IsFiniteMeasure (L.μ.restrict (B.region G)) := by rw [← slice_box]; infer_instance
  apply ext_restrict_region
  intro C _ _
  rw [← slice_box, ← slice_box]
  exact h C

theorem map_t_project_box (B : Box) :
    (L.project (B.profile G)).map Z.t =
      ENNReal.ofReal B.h • volume.restrict B.band.Ioo := by
  rw [project, slice_box, Measure.map_map Z.continuous_t.measurable measurable_fst]
  have eq : (Z.t (G := G)) ∘ (Prod.fst (β := ℝ)) = Prod.fst ∘ Z.base := rfl
  rw [eq, ← Measure.map_map measurable_fst Z.measurable_base,
    marginal_region, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.map_fst_prod, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]

@[simp] theorem comass_box (B : Box) : L.comass (B.profile G) = B.M := by
  unfold comass Z.freq
  rw [← integral_map Z.continuous_t.measurable.aemeasurable
      Real.continuous_exp.aestronglyMeasurable,
    map_t_project_box, integral_smul_measure, ENNReal.toReal_ofReal B.pos.le,
    Band.Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le B.band.lt.le,
    integral_exp, smul_eq_mul]
  rfl

/-! ## The Haar layer law -/

theorem measure_subgraph_haar :
    (haar G).μ P.subgraph = ∫⁻ z, ENNReal.ofReal (P z) ∂κ G := by
  change ((κ G).prod (volume.restrict (Ioi 0))) _ = _
  rw [Measure.prod_apply P.measurableSet_subgraph]
  refine lintegral_congr fun z => ?_
  change volume.restrict (Ioi 0) (Ioo 0 (P z)) = _
  rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
    Real.volume_Ioo, sub_zero]

theorem project_haar :
    (haar G).project P = (κ G).withDensity (fun z => ENNReal.ofReal (P z)) := by
  refine Measure.ext fun F hF => ?_
  rw [project_apply _ _ hF, inter_comm, ← Profile.subgraph_cut _ hF, measure_subgraph_haar,
    withDensity_apply _ hF, ← lintegral_indicator hF]
  refine lintegral_congr fun z => ?_
  by_cases hz : z ∈ F <;> simp [Profile.cut_apply _ _ hF, hz]

theorem integral_project_haar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Z G → E) :
    ∫ z, f z ∂((haar G).project P) = ∫ z, P z • f z ∂κ G := by
  rw [project_haar, integral_withDensity_eq_integral_toReal_smul
    P.measurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp

@[simp] theorem mass_haar : (haar G).mass P = P.mass := by
  simpa [Profile.mass] using integral_project_haar P (fun _ => (1 : ℝ))

@[simp] theorem comass_haar : (haar G).comass P = P.comass := by
  rw [comass, integral_project_haar, Profile.comass]
  simp_rw [smul_eq_mul, mul_comm]

theorem project_haar_box (B : Box) :
    (haar G).project (B.profile G) =
      ENNReal.ofReal B.h • (κ G).restrict (B.band.zone G) := by
  rw [project, slice_box, Box.region]
  simp only [haar]
  rw [← Measure.prod_restrict, Measure.map_fst_prod,
    Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self, Real.volume_Ioo, sub_zero]

end LayerLaw

@[simp] theorem Box.mass_profile (B : Box) (G : PhaseGroup) :
    (B.profile G).mass = B.m := by
  rw [← LayerLaw.mass_haar, LayerLaw.mass_box]

@[simp] theorem Box.comass_profile (B : Box) (G : PhaseGroup) :
    (B.profile G).comass = B.M := by
  rw [← LayerLaw.comass_haar, LayerLaw.comass_box]

/-! ## Induction via one-box profiles -/

namespace Profile

variable (P : Profile G)

theorem induction_inf_box {Φ : Profile G → Prop}
    (hs : ∀ {Q R}, Φ Q → Φ R → Φ (Q ⊔ R))
    (hb : ∀ B : Box, Φ (P ⊓ B.profile G)) : Φ P := by
  have aux : ∃ Q ≤ P, Φ Q ∧ ∀ z ∈ tsupport P, P z ≤ Q z := by
    refine P.compact.induction_on
      (p := fun K => ∃ Q ≤ P, Φ Q ∧ ∀ z ∈ K, P z ≤ Q z)
      ⟨_, inf_le_left, hb default, by simp⟩ ?_ ?_ ?_
    · rintro _ _ h ⟨Q, hQ, hQ', hh⟩
      exact ⟨Q, hQ, hQ', fun z hz => hh z (h hz)⟩
    · rintro _ _ ⟨Q, hQ, hQ', hh⟩ ⟨R, hR, hR', hh'⟩
      refine ⟨Q ⊔ R, sup_le hQ hR, hs hQ' hR', fun z => ?_⟩
      rw [sup_apply]
      exact fun h => h.elim (fun hz => le_max_of_le_left (hh _ hz))
        (fun hz => le_max_of_le_right (hh' _ hz))
    · intro z _
      obtain ⟨I, hI⟩ := Band.exists_t_interior z.t
      obtain ⟨r, hr⟩ := exists_gt P.height
      let B : Box := ⟨I, r, P.height_nonneg.trans_lt hr⟩
      refine ⟨I.zone G, mem_nhdsWithin_of_mem_nhds ((I.isOpen_zone G).mem_nhds hI),
        _, inf_le_left, hb B, fun x hx => ?_⟩
      rw [inf_apply, B.profile_of_mem hx]
      exact le_min le_rfl ((P.le_height _).trans hr.le)
  obtain ⟨Q, hQ, hQ', hh⟩ := aux
  have h : P ≤ Q := by
    intro z
    by_cases hz : P z = 0
    · exact hz.trans_le (Q.nonneg _)
    · exact hh _ (subset_tsupport _ hz)
  rwa [h.antisymm hQ]

theorem induction_one_box {Φ : Profile G → Prop}
    (hs : ∀ {Q R}, Φ Q → Φ R → Φ (Q ⊔ R))
    (hb : ∀ (B : Box) (Q : Profile G), Q ≤ B.profile G → Φ Q) : Φ P :=
  P.induction_inf_box hs (fun B => hb B _ inf_le_right)

end Profile
end OAI.NumberTheory.BSD

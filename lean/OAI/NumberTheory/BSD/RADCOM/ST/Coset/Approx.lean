module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.BoxProfile
public import OAI.NumberTheory.BSD.RADCOM.ST.Coset.Topology

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.ST.Coset
open Set Function MeasureTheory
open scoped ENNReal symmDiff

variable {G : QGroup}

section Measure

variable {X : Type*} [MeasurableSpace X]

/-- Profile intensity pushed to a factor. -/
def factorMeasure (i : Intensity G) (c : Z G → X) (P : Profile G) : Measure X :=
  (i.μ.restrict P.hypo).map (fun y => c y.1)

instance (i : Intensity G) (c : Z G → X) (P : Profile G) :
    IsFiniteMeasure (factorMeasure i c P) := by
  have : IsFiniteMeasure (i.μ.restrict P.hypo) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr (i.finite P)⟩
  unfold factorMeasure
  infer_instance

lemma factor_real (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    (P : Profile G) {A : Set X} (hA : MeasurableSet A) :
    (factorMeasure i c P).real A = i.m (P.piece (c ⁻¹' A)) := by
  have hm : Measurable (fun x : Z G × ℝ => c x.1) := hc.comp measurable_fst
  rw [factorMeasure, Measure.real, Measure.map_apply hm hA,
    Measure.restrict_apply (hm hA), Intensity.m, Measure.real]
  congr 2
  ext x
  simp only [mem_inter_iff, mem_preimage, Profile.mem_hypo, P.piece_apply (hc hA)]
  by_cases h : c x.1 ∈ A
  · simp [indicator, h]
  · simp [indicator, h]

lemma mass_two (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    (P : Profile G) {A : Set X} (hA : MeasurableSet A) :
    i.m (P.piece (c ⁻¹' A)) + i.m (P.piece (c ⁻¹' Aᶜ)) = i.m P := by
  rw [← factor_real i hc P hA, ← factor_real i hc P hA.compl,
    measureReal_add_measureReal_compl hA, factor_real i hc P MeasurableSet.univ]
  congr 1
  ext x
  simp [P.piece_apply MeasurableSet.univ]

lemma δ_on (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    {P Q V : Profile G} (hp : P ≤ V) (hq : Q ≤ V) {F : Set X} (hF : MeasurableSet F)
    (he : ∀ z, c z ∈ F → P z = Q z) :
    i.δ P Q ≤ (factorMeasure i c V).real Fᶜ := by
  let W := V.piece (c ⁻¹' Fᶜ)
  have hj : P ⊔ Q ≤ P ⊓ Q ⊔ W := by
    intro z
    simp only [Profile.sup_apply, Profile.inf_apply]
    by_cases hz : c z ∈ F
    · simp [he z hz]
    · refine le_sup_of_le_right ?_
      rw [show W z = V z by
        unfold W
        rw [V.piece_apply (hc hF.compl), indicator_of_mem (show _ from hz)]]
      exact sup_le (hp z) (hq z)
  rw [Intensity.δ_eq, factor_real i hc V hF.compl]
  change _ ≤ i.m W
  linarith [i.m_mono hj, i.m_sup_add_m_inf (P ⊓ Q) W, i.m_nonneg ((P ⊓ Q) ⊓ W)]

lemma extra_on (i : Intensity G) {c : Z G → X} (hc : Measurable c)
    {P Q V W : Profile G} (hp : P ≤ V) (hq : Q ≤ W) (hvw : V ≤ W)
    {F : Set X} (hF : MeasurableSet F)
    (he : ∀ z, c z ∈ F → Q z ⊓ V z ≤ P z) :
    i.m (P ⊔ Q) - i.m P ≤ (factorMeasure i c V).real Fᶜ + (i.m W - i.m V) := by
  have h₁ : P ≤ (P ⊔ Q) ⊓ V := le_inf le_sup_left hp
  have h₂ : (P ⊔ Q) ⊔ V ≤ W := sup_le (sup_le (hp.trans hvw) hq) hvw
  have he' : i.δ P ((P ⊔ Q) ⊓ V) ≤ _ :=
    δ_on i hc hp inf_le_right hF (fun z hz =>
      le_antisymm (h₁ z) (by
        rw [Profile.inf_apply, Profile.sup_apply, inf_sup_right]
        exact sup_le inf_le_left (he z hz)))
  rw [i.δ_of_le h₁] at he'
  linarith [i.m_mono h₂, i.m_sup_add_m_inf (P ⊔ Q) V]

end Measure

lemma slab_excess {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
    (marginal : MeasurePreserving Z.t σ volume)
    (P : Profile G) (z : Z G)
    {a b h w : ℝ} (hab : a ≤ b) (hw : w < (b-a) * h)
    (slab : ∀ y ∈ σ.support, (z/y).t ∈ Icc a b → P (z/y) = h) :
    w < ∫ y, P (z/y) ∂σ := by
  have hi : Integrable (fun y => P (z/y)) σ :=
    (P.pull (Homeomorph.divLeft z)).integrable' σ
  let S : Set (Z G) := Z.t ⁻¹' Icc (z.t-b) (z.t-a)
  have hm : MeasurableSet (S : Set (Z G)) := marginal.measurable measurableSet_Icc
  refine lt_of_lt_of_le ?_ (setIntegral_le_integral (s := S) hi
    (.of_forall fun y => P.nonneg _))
  have he : (fun y => P (z/y)) =ᵐ[σ.restrict S] fun _ => h := by
    filter_upwards [ae_restrict_of_ae Measure.support_mem_ae, ae_restrict_mem hm] with y hy hy'
    apply slab _ hy
    rw [Z.t_div]
    exact ⟨le_sub_comm.mpr hy'.2, sub_le_comm.mpr hy'.1⟩
  rw [integral_congr_ae he, setIntegral_const, smul_eq_mul,
    marginal.measureReal_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_real_Icc, sub_sub_sub_cancel_left, max_eq_left (sub_nonneg.mpr hab)]
  exact hw

lemma profile_taper {K S : Set (Z G)} (hK : IsCompact K) (hS : IsOpen S)
    (sub : K ⊆ S) {h : ℝ} (hh : 0 ≤ h) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧ tsupport P ⊆ S ∧ ∀ z ∈ K, P z = h := by
  obtain ⟨b, h1, hc, hs, hr⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK hS sub
  let f : Z G → ℝ := fun z => h * b z
  have cont : Continuous f := continuous_const.mul b.continuous
  have bound (z) : f z ≤ h := mul_le_of_le_one_right hh (hr z).2
  have supp : support f ⊆ support b := fun z hz bz => hz (by simp [f, bz])
  let P : Profile G :=
    ⟨f, fun z => mul_nonneg hh (hr z).1, cont.measurable, Profile.bddAbove_of_le _ bound,
      HasCompactSupport.mono hc supp⟩
  exact ⟨P, cont, bound, (closure_mono supp).trans hs, fun z hz => by
    change h * b z = h
    rw [show b z = 1 from h1 hz, mul_one]⟩

open Filter Topology in
lemma inner_slab (B : Box) {h : ℝ} (hh : B.h < h) :
    ∃ a b : ℝ, a ≤ b ∧ Icc a b ⊆ B.carrier ∧ B.mass < (b-a) * h := by
  have hpos : B.mass < (B.hi - 0 - (B.lo + 0)) * h := by
    rw [sub_zero, add_zero, mul_comm]
    exact mul_lt_mul_of_pos_right hh B.ell_pos
  have hlt : B.lo + 0 < B.hi - 0 := by simpa using B.lo_lt_hi
  have h₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B.lo + δ < B.hi - δ := mem_nhdsWithin_of_mem_nhds <|
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hlt
  have h₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), B.mass < (B.hi - δ - (B.lo + δ)) * h :=
    mem_nhdsWithin_of_mem_nhds <| (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds hpos
  obtain ⟨δ, ⟨h₁, h₂⟩, hδ⟩ := ((h₁.and h₂).and self_mem_nhdsWithin).exists
  exact ⟨_, _, h₁.le, Icc_subset_Ioo (lt_add_of_pos_right _ hδ) (sub_lt_self _ hδ), h₂⟩

lemma excess_taper {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]
    (marginal : MeasurePreserving Z.t σ volume)
    {X : Type*} [TopologicalSpace X] {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)
    (B : Box) {h : ℝ} (hh : B.h < h)
    {J U : Set X} (hJ : IsClosed J) (hU : IsOpen U) (sub : J ⊆ U) :
    ∃ P : Profile G, Continuous P ∧ (∀ z, P z ≤ h) ∧
      (∀ z, P z ≠ 0 → z.t ∈ B.carrier ∧ c z ∈ U) ∧
      (∀ z, c z ∈ J → B.mass < ∫ y, P (z/y) ∂σ) := by
  obtain ⟨a, b, hab, hs, hw⟩ := inner_slab B hh
  have hK := (Z.isCompact_t (G := G) (isCompact_Icc (a := a) (b := b))).inter_right (hJ.preimage hc)
  have hS : IsOpen (Z.t ⁻¹' B.carrier ∩ c ⁻¹' U) :=
    (isOpen_Ioo.preimage Z.continuous_t).inter (hU.preimage hc)
  obtain ⟨P, hp, bound, supp, full⟩ := profile_taper hK hS
    (fun _ hz => ⟨hs hz.1, sub hz.2⟩) (B.h_nonneg.trans hh.le)
  refine ⟨P, hp, bound, fun _ hz => supp (subset_closure hz), ?_⟩
  exact fun z hz => slab_excess marginal P z hab hw fun y hy hy' =>
    full _ ⟨hy', show c (z/y) ∈ J by rw [inv y hy]; exact hz⟩

lemma piece_le (P : Profile G) {A : Set (Z G)} (hA : MeasurableSet A) : P.piece A ≤ P := by
  intro z
  rw [P.piece_apply hA]
  exact indicator_le_self' (fun x _ => P.nonneg x) _

/-- Simultaneous excess cover over a set: everywhere in the set, either
the first two profiles both have excess or the last has excess. -/
def TripleCover (σ : Measure (Z G)) (w : ℝ) (P Q R : Profile G) (S : Set (Z G)) : Prop :=
  ∀ z ∈ S,
    ((w < ∫ y, P (z/y) ∂σ) ∧ (w < ∫ y, Q (z/y) ∂σ)) ∨
    (w < ∫ y, R (z/y) ∂σ)

section Approx

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {σ : Measure (Z G)} [IsFiniteMeasureOnCompacts σ]

/-- Approximate a mask on one box by a continuous profile with guaranteed excess
throughout the inverse image of `J`. -/
lemma mask_approx (marginal : MeasurePreserving Z.t σ volume)
    (i : Intensity G) {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)
    (B : Box) {A J U : Set X} (hA : MeasurableSet A)
    (hJ : IsClosed J) (hU : IsOpen U) (sub : J ⊆ U) {ε : ℝ} (hε : 0 < ε)
    (loss : (factorMeasure i c B.profile).real (U \ A) ≤ ε/2) :
    ∃ Q : Profile G, Continuous Q ∧
      i.m (B.profile.piece (c ⁻¹' A) ⊔ Q) - i.m (B.profile.piece (c ⁻¹' A)) ≤ ε ∧
      ∀ z, c z ∈ J → B.mass < ∫ y, Q (z/y) ∂σ := by
  let h := B.h + (ε/2) / B.ell
  have hh : B.h < h := lt_add_of_pos_right _ (by positivity)
  let D : Box := ⟨B.band, h, B.h_nonneg.trans hh.le⟩
  have growth : i.m D.profile - i.m B.profile = ε/2 := by
    rw [i.m_profile, i.m_profile]
    change h * B.ell - B.h * B.ell = _
    rw [← sub_mul, show h - B.h = _ from add_sub_cancel_left ..,
      div_mul_cancel₀ _ B.ell_pos.ne']
  obtain ⟨Q, hQ, bound, supp, excess⟩ := excess_taper marginal hc inv B hh hJ hU sub
  have hle : Q ≤ D.profile := by
    intro z
    by_cases hz : Q z = 0
    · rw [hz]; exact D.profile.nonneg _
    · rw [D.profile_of_mem (supp z hz).1]; exact bound z
  refine ⟨Q, hQ, ?_, excess⟩
  have hm := hc.measurable hA
  refine (extra_on i hc.measurable (piece_le _ hm) hle (Box.profile_mono (show B ≤ D from ⟨le_rfl, hh.le⟩))
    (hU.measurableSet.diff hA).compl ?_).trans ?_
  · intro z hz
    by_cases hq : Q z = 0
    · exact inf_le_left.trans (hq.le.trans (Profile.nonneg _ _))
    have ha : z ∈ c ⁻¹' A := by
      by_contra hn
      exact hz ⟨(supp z hq).2, hn⟩
    rw [Profile.piece_apply _ hm, indicator_of_mem ha]
    exact inf_le_right
  · rw [compl_compl, growth]; linarith

variable [T2Space X] [CompactSpace X] [SecondCountableTopology X]

private lemma open_pair (ν ν' : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure ν']
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ⊇ A, IsOpen U ∧ ν.real (U \ A) ≤ ε ∧ ν'.real (U \ A) ≤ ε := by
  obtain ⟨U, hUA, hU, -, h⟩ := hA.exists_isOpen_sdiff_lt (measure_ne_top (ν + ν') _)
    (ENNReal.ofReal_pos.mpr hε).ne'
  rw [Measure.add_apply] at h
  refine ⟨U, hUA, hU, ?_, ?_⟩ <;>
    rw [Measure.real, ← ENNReal.toReal_ofReal hε.le] <;>
    apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  · exact le_self_add.trans h.le
  · exact le_add_self.trans h.le

lemma cover_approx (marginal : MeasurePreserving Z.t σ volume)
    (i : Intensity G) {c : Z G → X}
    (hc : Continuous c) (inv : ∀ y ∈ σ.support, ∀ z, c (z/y) = c z)
    {B D : Box} {w : ℝ} (hB : B.mass = w) (hD : D.mass = w)
    {A : Set X} (hA : MeasurableSet A) {ε : ℝ} (hε : 0 < ε) :
    let P₀ := B.profile.piece (c ⁻¹' A)
    let Q₀ := D.profile.piece (c ⁻¹' A)
    let R₀ := B.profile.piece (c ⁻¹' Aᶜ)
    ∃ P Q R : Profile G, Continuous P ∧ Continuous Q ∧ Continuous R ∧
      i.m (P₀ ⊔ P) - i.m P₀ ≤ ε ∧
      i.m (Q₀ ⊔ Q) - i.m Q₀ ≤ ε ∧
      i.m (R₀ ⊔ R) - i.m R₀ ≤ ε ∧
      TripleCover σ w P Q R univ := by
  let ν := factorMeasure i c B.profile
  let ν' := factorMeasure i c D.profile
  obtain ⟨U, sU, hU, p, q⟩ := open_pair ν ν' hA (half_pos hε)
  obtain ⟨V, sV, hV, r, -⟩ := open_pair ν ν' hA.compl (half_pos hε)
  have cover : univ ⊆ U ∪ V := by simpa using union_subset_union sU sV
  obtain ⟨J, T, hJ, hT, sJ, sT, he⟩ := isCompact_univ.binary_compact_cover hU hV cover
  obtain ⟨P, hP, mP, xP⟩ := mask_approx marginal i hc inv B hA hJ.isClosed hU sJ hε p
  obtain ⟨Q, hQ, mQ, xQ⟩ := mask_approx marginal i hc inv D hA hJ.isClosed hU sJ hε q
  obtain ⟨R, hR, mR, xR⟩ := mask_approx marginal i hc inv B hA.compl hT.isClosed hV sT hε r
  refine ⟨P, Q, R, hP, hQ, hR, mP, mQ, mR, fun z _ => ?_⟩
  rcases he.subset (mem_univ (c z)) with hj|ht
  · exact .inl ⟨hB.symm.trans_lt (xP z hj), hD.symm.trans_lt (xQ z hj)⟩
  · exact .inr (hB.symm.trans_lt (xR z ht))

end Approx

end OAI.NumberTheory.BSD.RADCOM.ST.Coset

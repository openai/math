module

public import OAI.NumberTheory.Langlands.AG.AmpleCut
public import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-!
# Affine loci
-/

public section

open CategoryTheory CategoryTheory.Category

namespace OAI.NumberTheory.Langlands.AG

open Space QC

variable {k : Type} [CommRing k] {X Y Z : Space k}
variable {U V : Set X.Pt}

/-- An affine open in a space. -/
structure AffineLocus (U : Set X.Pt) : Prop where
  isOpen : IsOpen U
  affine : IsAffine (X.onSet U).space

namespace AffineLocus

lemma openImm (h : AffineLocus U) : OpenImm (X.onSet U).ι :=
  openImm_onSet h.isOpen

lemma range {f : Y ⟶ X} (hf : OpenImm f) :
    AffineLocus (Set.range (ptMap f)) ↔ IsAffine Y := by
  let S := X.onSet (Set.range (ptMap f))
  obtain ⟨a, ha⟩ := (openImm_onSet hf.isOpen).exists_lift f
    (range_ptMap_onSet _).ge
  obtain ⟨b, hb⟩ := hf.exists_lift S.ι (range_ptMap_onSet _).le
  have := hf.mono
  let e : Y ≅ S.space := ⟨a, b, by rw [← cancel_mono f, assoc, hb, ha, id_comp],
    by rw [← cancel_mono S.ι, assoc, ha, hb, id_comp]⟩
  exact ⟨fun h ↦ h.affine.of_iso e.symm, fun h ↦ ⟨hf.isOpen, h.of_iso e⟩⟩

lemma univ : AffineLocus (Set.univ : Set X.Pt) ↔ IsAffine X := by
  simpa [show ptMap (𝟙 X) = id from funext ptMap_id] using range (.of_isIso (𝟙 X))

lemma image (h : AffineLocus U) {j : X ⟶ Y} (hj : OpenImm j) :
    AffineLocus (ptMap j '' U) := by
  have := (range (h.openImm.comp hj)).mpr h.affine
  rwa [ptMap_comp', Set.range_comp, range_ptMap_onSet] at this

lemma preimage_iff {j : Y ⟶ X} (hj : OpenImm j) (hsub : U ⊆ Set.range (ptMap j)) :
    AffineLocus (ptMap j ⁻¹' U) ↔ AffineLocus U := by
  constructor
  · intro h
    simpa only [Set.image_preimage_eq_of_subset hsub] using h.image hj
  · intro h
    obtain ⟨a, ha⟩ := hj.exists_lift (X.onSet U).ι (by rwa [range_ptMap_onSet])
    have := hj.mono
    have ho : OpenImm a := .of_comp (g := j) (ha.symm ▸ h.openImm)
    convert (range ho).mpr h.affine using 1
    calc
      _ = ptMap j ⁻¹' Set.range (ptMap (a ≫ j)) := by rw [ha, range_ptMap_onSet]
      _ = _ := by rw [ptMap_comp', Set.range_comp, Set.preimage_image_eq _ hj.pt.injective]

lemma inter_of_preimage {j : Y ⟶ X} (hj : OpenImm j)
    (h : AffineLocus (ptMap j ⁻¹' V)) :
    AffineLocus (Set.range (ptMap j) ∩ V) := by
  simpa only [Set.image_preimage_eq_inter_range, Set.inter_comm V] using h.image hj

lemma inter (hu : IsOpen U) (h : AffineLocus (ptMap (X.onSet U).ι ⁻¹' V)) :
    AffineLocus (U ∩ V) := by
  simpa only [range_ptMap_onSet] using inter_of_preimage (openImm_onSet hu) h

lemma affine_domain {f : Y ⟶ X} (hf : Affine f) (hx : IsAffine X) : IsAffine Y := by
  obtain ⟨A, ⟨e⟩⟩ := hx
  exact hf (show IsPullback (𝟙 Y) (f ≫ e.inv) f e.hom from
    .of_horiz_isIso ⟨by simp⟩)

lemma preimage (h : AffineLocus U) {f : Y ⟶ X} (hf : Affine f) :
    AffineLocus (ptMap f ⁻¹' U) :=
  ⟨h.isOpen.preimage (continuous_ptMap _),
    affine_domain (Relative.base hf ((X.onSet U).isPullback_preimage f)) h.affine⟩

lemma pullback {f : Y ⟶ X} (h : AffineLocus (ptMap f ⁻¹' U))
    {a : Z ⟶ (X.onSet U).space} {b : Z ⟶ Y}
    (sq : IsPullback a b (X.onSet U).ι f) :
    IsAffine Z :=
  h.affine.of_iso (IsPullback.isoIsPullback _ _ ((X.onSet U).isPullback_preimage f).flip sq)

lemma exists_chart (h : AffineLocus U) : ∃ c : Chart X, c.range = U := by
  obtain ⟨A, ⟨e⟩⟩ := h.affine
  let j := e.hom ≫ (X.onSet U).ι
  have hj : OpenImm j := (OpenImm.of_isIso e.hom).comp h.openImm
  let c : Chart X := ⟨A, j.app (𝟙 _), by rwa [IsChart, ofPoint_app_id]⟩
  have e₁ : c.ι = j := ofPoint_app_id j
  have e₂ : Function.Surjective (ptMap e.hom) := (ptHomeo e).surjective
  refine ⟨c, ?_⟩
  rw [← c.range_ptMap, e₁, ptMap_comp', Set.range_comp, e₂.range_eq, Set.image_univ,
    range_ptMap_onSet]

lemma chart (c : Chart X) : AffineLocus c.range := by
  rw [← c.range_ptMap]
  exact (range c.openImm).mpr (.spec _)

lemma isCompact (h : AffineLocus U) : IsCompact U := by
  obtain ⟨c, rfl⟩ := h.exists_chart
  exact isCompact_range (continuous_point _)

lemma basicOpen {A : CommAlgCat.{0} k} (a : A) :
    AffineLocus (ptSpec A ⁻¹' (PrimeSpectrum.basicOpen a : Set _)) := by
  rw [← range_primeMap_toAway, ← range_ptMap_Spec_map]
  exact (range (openImm_toAway _)).mpr (.spec _)

end AffineLocus

namespace QC.Sec

variable {A : CommAlgCat.{0} k} {L : Line X} (s : L.sheaf.Sec)

lemma awayOpenImm : OpenImm s.away.ι :=
  openImm_onSet (s.isOpen_nonvanishing L.isLine.isBundle)

lemma preimage_nonvanishing_frame {x : X A} (e : L.Frame x) :
    ptMap (ofPoint x) ⁻¹' s.nonvanishing =
    ptSpec A ⁻¹' (PrimeSpectrum.basicOpen (e.coeff (s.eval x)) : Set _) := by
  ext p
  rw [Set.mem_preimage, ptMap_ofPoint]
  exact s.point_mem_nonvanishing_frame e _

lemma affineAway [TargetLocal (k := k) Affine] : Affine s.away.ι := by
  refine TargetLocal.mk_local s.awayOpenImm.relZariski ?_
  intro B x p
  obtain ⟨m, d, hm⟩ := L.exists_pair_notMem x _ p.isPrime.ne_top
  apply Near.of_away hm
  intro D ψ
  let φ := toAway (d m) ≫ ψ
  let e := (L.isFrame_map_of_pair m d φ rfl (isUnit_comp_toAway _ ψ)).frame
  have ha : AffineLocus (ptMap (ofPoint (X.map φ x)) ⁻¹' s.nonvanishing) := by
    rw [s.preimage_nonvanishing_frame e]
    exact .basicOpen _
  intro E T i f j sq
  exact IsAffine.of_pullback sq (ha.pullback (pb.isPullback _ _)) (.spec _) (.spec _)

end QC.Sec

variable [TargetLocal (k := k) Affine] {ξ : Pic X}

lemma Pic.PCut.affine_ι (h : ξ.PCut U) : Affine (X.onSet U).ι := by
  obtain ⟨_, _, _, s, _, rfl⟩ := h
  exact s.affineAway

lemma Pic.PCut.affineLocus (h : ξ.PCut U) (hx : IsAffine X) : AffineLocus U :=
  ⟨h.isOpen, AffineLocus.affine_domain h.affine_ι hx⟩

lemma AffineLocus.inter_pCut (h : AffineLocus U) (hv : ξ.PCut V) :
    AffineLocus (U ∩ V) :=
  AffineLocus.inter h.isOpen ((hv.pull _).affineLocus h.affine)

lemma Pic.PCut.affine_of_subset (h : ξ.PCut U) (hv : AffineLocus V) (hle : U ⊆ V) :
    AffineLocus U := by
  simpa only [Set.inter_eq_self_of_subset_right hle] using hv.inter_pCut h

end OAI.NumberTheory.Langlands.AG

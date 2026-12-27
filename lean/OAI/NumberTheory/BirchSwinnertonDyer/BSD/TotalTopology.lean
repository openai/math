module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TotalMaps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ProperTopology
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Topological properties of points and total spaces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD

open Common Plate
open scoped Common.Analytic


set_option autoImplicit false
open _root_.Topology Topology TopologicalSpace AlgebraicGeometry

namespace Plate.TopPB

variable {X Y Z P : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace P] {a : P → X} {b : P → Y} {p : X → Z} {f : Y → Z}

open Filter

lemma isProperMap_fst (h : TopPB a b p f) (hf : IsProperMap f) : IsProperMap a := by
  refine isProperMap_iff_ultrafilter.mpr ⟨h.continuous_fst, ?_⟩
  intro L x hx
  have hy : Tendsto f (L.map b) (𝓝 (p x)) :=
    tendsto_map'_iff.mpr (((h.continuous_right.tendsto x).comp hx).congr h.w)
  obtain ⟨y,e,hy⟩ := hf.ultrafilter_le_nhds_of_tendsto hy
  obtain ⟨z,rfl,rfl⟩ := h.exists_lift _ _ e.symm
  refine ⟨z,rfl,?_⟩
  rw [← tendsto_id', h.embedding.tendsto_nhds_iff]
  exact hx.prodMk_nhds hy

lemma isLocalHomeomorph_fst (h : TopPB a b p f) (hf : IsLocalHomeomorph f) :
    IsLocalHomeomorph a := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict] at *
  intro z
  obtain ⟨U,hU,hu⟩ := hf (b z)
  exact ⟨_, h.continuous_snd.continuousAt.preimage_mem_nhds hU,
    ((TopPB.restrictPreimage h.continuous_snd U).paste_horiz h).isOpenEmbedding_fst hu⟩

end Plate.TopPB

namespace Common.Sch

variable {R : Type} [CommRing R] {B : Type} [TopologicalSpace B]
  {P X Y Z : Sch R} {f : P ⟶ X} {g : P ⟶ Y} {u : X ⟶ Z} {v : Y ⟶ Z}

lemma PtPullback.topPB (h : PtPullback f g u v) (r : R →+* ℂ) :
    TopPB (f.app r) (g.app r) (u.app r) (v.app r) where
  continuous_fst := f.continuous_app _
  continuous_snd := g.continuous_app _
  continuous_right := u.continuous_app _
  continuous_bottom := v.continuous_app _
  w x := congrArg (fun t => t.app r x) h.w
  exists_lift := h.lift
  ext := h.ext
  continuous hf hg := h.continuous_iff.mpr ⟨hf,hg⟩

lemma openLC_pt (X : Sch R) [Smooth X.scheme.hom] (r : R →+* ℂ) :
    OpenLC (X.pt r) := by
  apply OpenLC.local
  intro x
  obtain ⟨n,e,hx,-⟩ := X.exists_chart x
  exact ⟨_, hx, e.open_source, e.isOpenEmbedding_restrict.openLC⟩

lemma metrizableSpace_pt (X : Sch R)
    [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom] [IsSeparated X.scheme.hom]
    (r : R →+* ℂ) : MetrizableSpace (X.pt r) := by
  have := X.t2Space_pt r
  have := X.locallyCompact_pt r
  have := X.secondCountable_pt r
  infer_instance

local notation "base" => Int.castRingHom R
local notation "baseC" => Int.castRingHom ℂ

lemma PtPullback.topPB_total (h : PtPullback f g u v) (σ : Param R B) :
    TopPB (f.total σ) (g.total σ) (u.total σ) (v.total σ) := by
  refine TopPB.of_right ?_ (u.topPB_backTotal σ) (v.continuous_total σ)
    (fun x => congrArg (fun t => t.total σ x) h.w)
  exact (g.topPB_backTotal σ).paste_horiz
    ((h.along (.spec (Int.castRingHom R))).topPB baseC)


lemma topPB_total_prod (X Y : Sch R) (σ : Param R B) :
    TopPB ((prodFst X Y).total σ) ((prodSnd X Y).total σ) (X.projTotal σ) (Y.projTotal σ) := by
  refine TopPB.of_right ?_ (X.topPB_backTotal σ) (Y.continuous_projTotal σ) (fun _ => rfl)
  exact ((prodSnd X Y).topPB_backTotal σ).paste_horiz
    ((X.pb_along_prod Y (.spec base)).topPB baseC)

namespace NatHom

lemma isOpenEmbedding_total (u : X ⟶ Y) [h : IsOpenImmersion u.scheme.left]
    (σ : Param R B) : IsOpenEmbedding (u.total σ) := by
  have : IsOpenImmersion (u.restrict base).scheme.left := prop_along @IsOpenImmersion u h _
  exact (u.topPB_backTotal σ).flip.isOpenEmbedding_fst ((u.restrict base).isOpenEmbedding_app baseC)

lemma isClosedEmbedding_total (u : X ⟶ Y) [h : IsClosedImmersion u.scheme.left]
    (σ : Param R B) : IsClosedEmbedding (u.total σ) := by
  have : IsClosedImmersion (u.restrict base).scheme.left := prop_along @IsClosedImmersion u h _
  exact (u.topPB_backTotal σ).flip.isClosedEmbedding_fst ((u.restrict base).isClosedEmbedding_app baseC)

lemma isEmbedding_total (u : X ⟶ Y) [h : IsImmersion u.scheme.left]
    (σ : Param R B) : IsEmbedding (u.total σ) := by
  have : IsImmersion (u.restrict base).scheme.left := prop_along @IsImmersion u h _
  exact (u.topPB_backTotal σ).flip.isEmbedding_fst ((u.restrict base).isEmbedding_app baseC)

lemma isOpenMap_total (u : X ⟶ Y) [h : Smooth u.scheme.left]
    (σ : Param R B) : IsOpenMap (u.total σ) := by
  have : Smooth (u.restrict base).scheme.left := prop_along @Smooth u h _
  exact (u.topPB_backTotal σ).flip.isOpenMap_fst ((u.restrict base).isOpenMap_app baseC)

lemma isLocalHomeomorph_total (u : X ⟶ Y) [h : Etale u.scheme.left]
    (σ : Param R B) : IsLocalHomeomorph (u.total σ) := by
  have : Etale (u.restrict base).scheme.left := prop_along @Etale u h _
  exact (u.topPB_backTotal σ).flip.isLocalHomeomorph_fst ((u.restrict base).isLocalHomeomorph_app baseC)

lemma isProperMap_total (u : X ⟶ Y) [h : UniversallyClosed u.scheme.left]
    (σ : Param R B) : IsProperMap (u.total σ) := by
  have : UniversallyClosed (u.restrict base).scheme.left := prop_along @UniversallyClosed u h _
  exact (u.topPB_backTotal σ).flip.isProperMap_fst ((u.restrict base).isProperMap_app baseC)

end NatHom

lemma isOpenEmbedding_projTotal (X : Sch R) [h : IsOpenImmersion X.scheme.hom]
    (σ : Param R B) : IsOpenEmbedding (X.projTotal σ) := by
  have : IsOpenImmersion (X.projRestrict base).scheme.left := X.prop_projAlong @IsOpenImmersion h _
  exact (X.topPB_backTotal σ).flip.isOpenEmbedding_fst ((X.projRestrict base).isOpenEmbedding_app baseC)

lemma isClosedEmbedding_projTotal (X : Sch R) [h : IsClosedImmersion X.scheme.hom]
    (σ : Param R B) : IsClosedEmbedding (X.projTotal σ) := by
  have : IsClosedImmersion (X.projRestrict base).scheme.left := X.prop_projAlong @IsClosedImmersion h _
  exact (X.topPB_backTotal σ).flip.isClosedEmbedding_fst ((X.projRestrict base).isClosedEmbedding_app baseC)

lemma isEmbedding_projTotal (X : Sch R) [h : IsImmersion X.scheme.hom]
    (σ : Param R B) : IsEmbedding (X.projTotal σ) := by
  have : IsImmersion (X.projRestrict base).scheme.left := X.prop_projAlong @IsImmersion h _
  exact (X.topPB_backTotal σ).flip.isEmbedding_fst ((X.projRestrict base).isEmbedding_app baseC)

lemma isOpenMap_projTotal (X : Sch R) [h : Smooth X.scheme.hom]
    (σ : Param R B) : IsOpenMap (X.projTotal σ) := by
  have : Smooth (X.projRestrict base).scheme.left := X.prop_projAlong @Smooth h _
  exact (X.topPB_backTotal σ).flip.isOpenMap_fst ((X.projRestrict base).isOpenMap_app baseC)

lemma isLocalHomeomorph_projTotal (X : Sch R) [h : Etale X.scheme.hom]
    (σ : Param R B) : IsLocalHomeomorph (X.projTotal σ) := by
  have : Etale (X.projRestrict base).scheme.left := X.prop_projAlong @Etale h _
  exact (X.topPB_backTotal σ).flip.isLocalHomeomorph_fst ((X.projRestrict base).isLocalHomeomorph_app baseC)

lemma isProperMap_projTotal (X : Sch R) [h : UniversallyClosed X.scheme.hom]
    (σ : Param R B) : IsProperMap (X.projTotal σ) := by
  have : UniversallyClosed (X.projRestrict base).scheme.left := X.prop_projAlong @UniversallyClosed h _
  exact (X.topPB_backTotal σ).flip.isProperMap_fst ((X.projRestrict base).isProperMap_app baseC)

lemma t2Space_total (X : Sch R) [h : IsSeparated X.scheme.hom] [T2Space B]
    (σ : Param R B) : T2Space (X.total σ) := by
  have : IsSeparated (spec base).scheme.hom := by
    apply (MorphismProperty.cancel_left_of_respectsIso @IsSeparated
      ((spec base).probe (specId base)) _).mp
    rw [probe_over]
    infer_instance
  have : IsSeparated (X.restrict base).scheme.hom := by
    have : IsSeparated (X.projRestrict base).scheme.left := X.prop_projAlong @IsSeparated h _
    rw [← Over.w (X.projRestrict base).scheme]; infer_instance
  have : T2Space X.totalUniv := (X.restrict base).t2Space_pt _
  exact (X.isEmbedding_total σ).t2Space

@[instance_reducible]
def totalConstant (X : Sch R) (σ : Param R B) (r : R →+* ℂ)
    (h : ∀ b, σ b = r) :
    X.total σ ≃ₜ B × X.pt r :=
  (X.mapTotalHomeo (.id _) continuous_id (ω := Param.const B r) h).trans
    (X.constTotal B r)

@[instance_reducible]
def trivialTotal (σ : Param R B) : (trivial R).total σ ≃ₜ B :=
  letI : Unique ((trivial ℤ).pt baseC) := inferInstanceAs (Unique Unit)
  ((trivial ℤ).totalConstant (σ.pre base) baseC (fun _ => Subsingleton.elim ..)).trans
    (Homeomorph.prodUnique _ _)

@[instance_reducible]
def AffineSpace.totalHomeo (ι : Type) (σ : Param R B) :
    (affineSpace R ι).total σ ≃ₜ B × (ι → ℂ) :=
  ((affineSpace ℤ ι).totalConstant (σ.pre base) baseC (fun _ => Subsingleton.elim ..)).trans
    ((Homeomorph.refl _).prodCongr (AffineSpace.homeo ι _))

@[instance_reducible]
def totalProdAffine (X : Sch R) (ι : Type) (σ : Param R B) :
    (X.prod (affineSpace R ι)).total σ ≃ₜ X.total σ × (ι → ℂ) where
  toFun z := (⟨z.1,z.2.1⟩, z.2.2)
  invFun z := ⟨z.1.1,z.1.2,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((X.prodFst _).continuous_total σ).prodMk
      (((AffineSpace.totalHomeo ι σ).continuous.comp ((X.prodSnd _).continuous_total σ)).snd)
  continuous_invFun :=
    (X.topPB_total_prod _ σ).continuous continuous_fst
      ((AffineSpace.totalHomeo ι σ).symm.continuous.comp
        (((X.continuous_projTotal σ).comp continuous_fst).prodMk continuous_snd))

namespace AffChart

variable (c : X.AffChart) {σ : Param R B}

lemma mem_range_total (z : X.total σ) :
    z ∈ Set.range (c.hom.total σ) ↔ c.contains z.2 :=
  ⟨by rintro ⟨x,rfl⟩; exact (c.contains_iff_range _).mpr ⟨x.2,rfl⟩,
    fun h => ⟨⟨z.1, c.liftPt h⟩, congrArg (Sigma.mk _) (c.app_liftPt h)⟩⟩

lemma exists_total_homeo' {D : Type} [TopologicalSpace D] {g : X.total σ → D}
    (h : IsLocalHomeomorph (g ∘ c.hom.total σ))
    {x : X.total σ} (hx : c.contains x.2) :
    ∃ e : OpenPartialHomeomorph (X.total σ) D, x ∈ e.source ∧ (⇑e) = g ∧
      ∀ z ∈ e.source, c.contains z.2 := by
  obtain ⟨y,rfl⟩ := (c.mem_range_total _).mpr hx
  obtain ⟨e,he,eq⟩ := IsLocalHomeomorphOn.of_comp_right
    (s := Set.univ) h.isLocalHomeomorphOn
    (c.hom.isLocalHomeomorph_total σ).isLocalHomeomorphOn
    _ ⟨y, True.intro, rfl⟩
  exact ⟨e.restrOpen _ (c.isOpen_contains_total σ), ⟨he,hx⟩, eq.symm, fun _ h => h.2⟩

variable {ι : Type} (v : ι → c.S)

lemma exists_total_homeo [Etale (c.toAffine v).scheme.left]
    {x : X.total σ} (hx : c.contains x.2) :
    ∃ e : OpenPartialHomeomorph (X.total σ) (B × (ι → ℂ)), x ∈ e.source ∧
      (⇑e) = (fun z => (z.1,c.coords v z.2)) ∧ ∀ z ∈ e.source, c.contains z.2 := by
  have h : (fun z : X.total σ => (z.1,c.coords v z.2)) ∘ c.hom.total σ =
      (AffineSpace.totalHomeo ι σ) ∘ (c.toAffine v).total σ :=
    funext fun z => Prod.ext rfl (c.coords_app v z.2)
  refine c.exists_total_homeo' ?_ hx
  rw [h]
  exact (AffineSpace.totalHomeo ι σ).isLocalHomeomorph.comp
    ((c.toAffine v).isLocalHomeomorph_total σ)

lemma exists_total_homeo_rel (u : X ⟶ Y) [Etale (c.toRelative u v).scheme.left]
    {x : X.total σ} (hx : c.contains x.2) :
    ∃ e : OpenPartialHomeomorph (X.total σ) (Y.total σ × (ι → ℂ)), x ∈ e.source ∧
      (⇑e) = (fun z => (u.total σ z,c.coords v z.2)) ∧ ∀ z ∈ e.source, c.contains z.2 := by
  have h : (fun z : X.total σ => (u.total σ z,c.coords v z.2)) ∘ c.hom.total σ =
      (Y.totalProdAffine ι σ) ∘ (c.toRelative u v).total σ :=
    funext fun z => Prod.ext rfl (c.coords_app v z.2)
  refine c.exists_total_homeo' ?_ hx
  rw [h]
  exact (Y.totalProdAffine ι σ).isLocalHomeomorph.comp
    ((c.toRelative u v).isLocalHomeomorph_total σ)

end AffChart

variable (X) [Smooth X.scheme.hom]

lemma exists_total_homeo {σ : Param R B} (x : X.total σ) :
    ∃ (n : ℕ) (e : OpenPartialHomeomorph (X.total σ) (B × (Fin n → ℂ))),
      x ∈ e.source ∧ ∀ z, (e z).1 = z.1 := by
  obtain ⟨c,n,v,hx,_⟩ := X.exists_etale_chart x.2
  obtain ⟨e,h,he,-⟩ := c.exists_total_homeo v (x := x) hx
  exact ⟨n,e,h, fun z => by rw [he]⟩

lemma openLC_total [OpenLC B] (σ : Param R B) : OpenLC (X.total σ) :=
  OpenLC.local fun x => by
    obtain ⟨n,e,h,-⟩ := X.exists_total_homeo x
    exact ⟨_,h,e.open_source,e.isOpenEmbedding_restrict.openLC⟩

lemma locallyCompact_total [LocallyCompactSpace B] (σ : Param R B) :
    LocallyCompactSpace (X.total σ) := by
  refine ⟨fun x U hU => ?_⟩
  obtain ⟨n,e,hx,-⟩ := X.exists_total_homeo x
  have := e.isOpenEmbedding_restrict.locallyCompactSpace
  obtain ⟨K,hK,h,hc⟩ := local_compact_nhds
    ((continuous_subtype_val.continuousAt (x := (⟨x,hx⟩ : e.source))).preimage_mem_nhds hU)
  exact ⟨_, e.open_source.isOpenMap_subtype_val.image_mem_nhds hK,
    Set.image_subset_iff.mpr h, hc.image continuous_subtype_val⟩

end Common.Sch
end BSD

end OAI.NumberTheory.BirchSwinnertonDyer

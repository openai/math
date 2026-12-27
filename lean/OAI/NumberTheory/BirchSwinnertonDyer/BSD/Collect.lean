module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Pt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Image

/-!
# Collect finitely many disjoint closed immersions

Auxiliary for Slice (Edge). Collect to one closed immersion
with source partitioned into open subschemes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

open AlgebraicGeometry CategoryTheory Limits Common Function

variable {I : Type}
open _root_.Topology Topology

lemma closedImmersion_sigmaDesc [Finite I] {X : I → Scheme.{0}} {Y : Scheme.{0}}
    (f : ∀ i, X i ⟶ Y) [∀ i, IsClosedImmersion (f i)]
    (h : Pairwise (Disjoint on fun i ↦ Set.range (f i))) :
    IsClosedImmersion (Sigma.desc f) := by
  have : SurjectiveOnStalks (Sigma.desc f) :=
    IsZariskiLocalAtSource.sigmaDesc (P := @SurjectiveOnStalks) fun _ ↦ inferInstance
  refine ⟨.of_continuous_injective_isClosedMap (Sigma.desc f).continuous ?_ ?_⟩
  · intro x y e
    obtain ⟨⟨i,x⟩,rfl⟩ := (sigmaMk X).surjective x
    obtain ⟨⟨j,y⟩,rfl⟩ := (sigmaMk X).surjective y
    simp only [sigmaMk_mk, ← Scheme.Hom.comp_apply, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc] at e
    obtain rfl : i = j := by
      by_contra n
      exact Set.disjoint_left.mp (h n) ⟨_,e⟩ ⟨_,rfl⟩
    rw [(f i).isClosedEmbedding.injective e]
  · intro s hs
    have e : Sigma.desc f '' s = ⋃ i, f i '' (Sigma.ι X i ⁻¹' s) := by
      ext
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨⟨i,x⟩,rfl⟩ := (sigmaMk X).surjective x
        rw [sigmaMk_mk] at *
        exact ⟨i,x,hx,by rw [← Scheme.Hom.comp_apply, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]⟩
      · rintro ⟨i,x,hx,rfl⟩
        exact ⟨_,hx,by rw [← Scheme.Hom.comp_apply, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]⟩
    rw [e]
    exact isClosed_iUnion_of_finite fun i ↦ (f i).isClosedMap _ (hs.preimage (Sigma.ι X i).continuous)

variable {R : Type} [CommRing R]

/-- The characteristic property of a partition into open subschemes. -/
structure OpenPartition {X : I → Sch R} {Z : Sch R} (j : ∀ i, X i ⟶ Z) : Prop where
  isOpen (i : I) : IsOpenImmersion (j i).scheme.left
  bijective : Bijective (fun x : Σ i, (X i).scheme.left ↦ (j x.1).scheme.left x.2)

namespace OpenPartition

variable {X : I → Sch R} {Z : Sch R} {j : ∀ i, X i ⟶ Z}

lemma bijective_app (h : OpenPartition j) {S : Type} [CommRing S] [IsLocalRing S] (r : R →+* S) :
    Bijective (fun x : Σ i, (X i).pt r ↦ (j x.1).app r x.2) := by
  have := h.isOpen
  constructor
  · rintro ⟨i,x⟩ ⟨k,y⟩ (e' : (j i).app r x = (j k).app r y)
    have e := e'
    apply congrArg Z.support at e
    rw [Sch.support_app, Sch.support_app] at e
    obtain rfl : i = k := congrArg Sigma.fst (h.bijective.1 (a₁ := ⟨i,_⟩) (a₂ := ⟨k,_⟩) e)
    rw [(j i).app_injective_of_mono r e']
  · intro z
    obtain ⟨⟨i,x⟩,hx⟩ := h.bijective.2 (Z.support z)
    obtain ⟨w,rfl⟩ := ((j i).range_app_local z).mpr ⟨x,hx⟩
    exact ⟨⟨_,_⟩,rfl⟩

end OpenPartition

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.exists_sigma (X : I → Sch R) :
    ∃ (Z : Sch R) (e : (∐ fun i ↦ (X i).scheme.left) ≅ Z.scheme.left),
      e.hom ≫ Z.scheme.hom = Sigma.desc (fun i ↦ (X i).scheme.hom) := by
  let e := ((Sch.toOver R).objObjPreimageIso
    (Over.mk (Sigma.desc fun i ↦ (X i).scheme.hom))).symm
  exact ⟨_, (Over.forget _).mapIso e, Over.w e.hom⟩

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.exists_scheme_left {X Y : Sch R}
    (f : X.scheme.left ⟶ Y.scheme.left) (h : f ≫ Y.scheme.hom = X.scheme.hom) :
    ∃ j : X ⟶ Y, j.scheme.left = f := by
  obtain ⟨j,hj⟩ := (Sch.toOver R).map_surjective
    (Over.homMk f h : (Sch.toOver R).obj X ⟶ (Sch.toOver R).obj Y)
  exact ⟨j, congrArg Over.Hom.left hj⟩

namespace QP

lemma collect_disjoint [Finite I] {X : I → QP R} {Y : QP R} (f : ∀ i, X i ⟶ Y)
    (hf : ∀ i, IsClosedImmersion (f i).hom.scheme.left)
    (h : Pairwise (Disjoint on fun i ↦ Set.range (f i).hom.scheme.left)) :
    ∃ (Z : QP R) (j : ∀ i, X i ⟶ Z) (g : Z ⟶ Y),
      OpenPartition (fun i ↦ (j i).hom) ∧ IsClosedImmersion g.hom.scheme.left ∧
        ∀ i, j i ≫ g = f i := by
  obtain ⟨Z,e,he⟩ := Sch.exists_sigma (fun i ↦ (X i).space)
  let F i := (f i).hom.scheme.left
  have ec : IsClosedImmersion (Sigma.desc F) := closedImmersion_sigmaDesc F h
  obtain ⟨g,hg⟩ : ∃ g : Z ⟶ Y.space, g.scheme.left = e.inv ≫ Sigma.desc F := by
    apply Sch.exists_scheme_left
    rw [Category.assoc, ← cancel_epi e.hom, Iso.hom_inv_id_assoc, he]
    apply Sigma.hom_ext
    intro i
    rw [_root_.CategoryTheory.Limits.Sigma.ι_comp_desc_assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
    exact Over.w _
  have gc : IsClosedImmersion g.scheme.left := by rw [hg]; infer_instance
  have sm : Smooth Z.scheme.hom := by
    have : Smooth (e.hom ≫ Z.scheme.hom) := by
      rw [he]
      exact IsZariskiLocalAtSource.sigmaDesc (P := @Smooth) fun i ↦ (X i).smooth
    exact (MorphismProperty.cancel_left_of_respectsIso (@Smooth) _ _).mp this
  have hj (i) : ∃ j : (X i).space ⟶ Z, j.scheme.left = Sigma.ι _ i ≫ e.hom := by
    apply Sch.exists_scheme_left
    rw [Category.assoc, he, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
  choose j hj using hj
  let Z' : QP R := ⟨Z, sm, by rw [← Over.w g.scheme]; infer_instance, Y.qp.of_immersion g⟩
  refine ⟨Z', fun i ↦ ⟨j i⟩, ⟨g⟩, ?_, gc, ?_⟩
  · change OpenPartition j
    constructor
    · intro i
      have : IsOpenImmersion (Sigma.ι (fun i ↦ (X i).space.scheme.left) i) :=
        inferInstanceAs (IsOpenImmersion ((sigmaOpenCover _).f i))
      rw [hj]; exact IsOpenImmersion.comp _ _
    have eq : (fun x : Σ i, (X i).space.scheme.left ↦ (j x.1).scheme.left x.2) =
        e.hom.homeomorph ∘ sigmaMk _ := by
      funext ⟨i,x⟩
      rw [hj, Function.comp_apply, sigmaMk_mk]
      rfl
    rw [eq]
    exact e.hom.homeomorph.bijective.comp (sigmaMk _).bijective
  · intro i
    refine QP.hom_ext <| (Sch.toOver R).map_injective ?_
    ext1
    change (j i ≫ g).scheme.left = _
    rw [Sch.scheme_comp, Over.comp_left, hj, hg, Category.assoc, Iso.hom_inv_id_assoc, _root_.CategoryTheory.Limits.Sigma.ι_comp_desc]
    rfl

lemma closed_of_comp {X Y Z : QP R} (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : IsClosedImmersion (f ≫ g).hom.scheme.left) :
    IsClosedImmersion f.hom.scheme.left := by
  rw [comp_hom, Sch.scheme_comp, Over.comp_left] at h
  exact IsClosedImmersion.of_comp _ g.hom.scheme.left

end QP

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate

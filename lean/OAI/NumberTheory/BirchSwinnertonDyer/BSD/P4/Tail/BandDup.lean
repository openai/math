module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Acyclic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BandFiltered
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tail.Filtered.Vanishing
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.FaceLimit.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Post
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceBaseChange
public import OAI.NumberTheory.BirchSwinnertonDyer.MapExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Preservation
public import OAI.NumberTheory.BirchSwinnertonDyer.Constants
public import OAI.NumberTheory.BirchSwinnertonDyer.All

/-!
# Laurent inner duplication
-/

@[expose] public section

noncomputable section

universe v u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex
open BSD.SharedCat BSD.P3.Stars BSD.P4.Wide

attribute [local instance] Abelian.hasFiniteBiproducts

namespace BSD.P4.Tail

variable {ι G : Type} [LinearOrder ι] [Group G]
  {p : Aster ι G → Prop} {b : Base ι G} {ℓ : ℝ} {bw : ι → ℝ}
  {C : Type u} [Category.{v} C] [Abelian C]

section
variable {D : Type*} [Category* D] [Abelian D] {F F' : C ⥤ D} (τ : F ⟶ F')
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  (B : Finset ι ⥤ C) (d : ℤ) (J : Finset ι) (n : ℤ)

lemma face_dup_of_iso
    (h : IsIso (homologyMap ((faceCochain d J).map (Functor.whiskerLeft B τ)) n)) :
    IsIso (τ.app (((faceCochain d J).obj B).homology n)) := by
  let : F.Additive := Functor.additive_of_preserves_binary_products _
  let : F'.Additive := Functor.additive_of_preserves_binary_products _
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _
    (((faceCochain d J).obj B).mapHomologyIso F' n).inv _ ?_
  rw [mapHomologyIso_inv_naturality_natTrans]
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (homologyMap (faceCochain.post d J F' B).hom n) _ ?_
  rw [Category.assoc, ← homologyMap_comp, faceCochain.post_natTrans, homologyMap_comp]
  infer_instance

end


lemma face_ses (d : ℤ) (J : Finset ι) {U V W : Finset ι ⥤ C} {f : U ⟶ V} {g : V ⟶ W}
    (h : IsSES f g) :
    IsSES ((faceCochain d J).map f) ((faceCochain d J).map g) := by
  unfold faceCochain
  exact h.map _

omit [LinearOrder ι] in
lemma fl_whiskerLeft {D : Type*} [Category* D] [Abelian D] {F F' : C ⥤ D} (τ : F ⟶ F')
    [PreservesLimitsOfSize.{0,0} F] [PreservesLimitsOfSize.{0,0} F']
    {X : Subtype p ⥤ C} (A : FaceLimit X) :
    (A.post F).map (A.post F') (Functor.whiskerLeft X τ) = Functor.whiskerLeft A.diagram τ := by
  ext s
  apply (A.post F').hom_ext
  intro U _
  rw [FaceLimit.map_app_proj]
  exact τ.naturality _

lemma hom_iso {U V W : CochainComplex C ℤ} {f : U ⟶ V} {g : V ⟶ W}
    (h : IsSES f g) {n} (h0 : U.ExactAt n) (h1 : U.ExactAt (n+1)) :
    IsIso (homologyMap g n) := by
  have := (h.exact₂ n).mono_iff.mpr (h0.isZero_homology.eq_of_src ..)
  have := (h.exact₃ n).epi_iff.mpr (h1.isZero_homology.eq_of_tgt ..)
  exact isIso_of_mono_of_epi _


namespace RootStrict

def pι (X : Subtype p ⥤ Band C) :
    (X ⋙ Band.posFunctor) ⋙ Ind.yoneda ⋙ Pro.const ⟶
      ((X ⋙ Band.laurFunctor C) ⋙ Pro.const) ⋙ Pro.map (Ind.map Pro.const) where
  app A := Pro.const.map (X.obj A).posLaur ≫ (Pro.mapConstIso _ _).inv
  naturality A B f := by
    change Pro.const.map (Ind.yoneda.map (Band.Hom.posMap (X.map f))) ≫ _ =
      _ ≫ (Pro.map _).map (Pro.const.map (Band.Hom.laurMap (X.map f)))
    erw [← Pro.const.map_comp_assoc, Band.Hom.posMap_laur, Pro.const.map_comp, Category.assoc,
      Category.assoc, Pro.mapConstIso_inv_naturality]

omit [LinearOrder ι] in
lemma isSES_pι (X : Subtype p ⥤ Band C) :
    IsSES (pι X) (Functor.whiskerLeft ((X ⋙ Band.laurFunctor C) ⋙ Pro.const)
      (Pro.mapNatTrans (Ind.mapNatTrans Pro.dup))) := by
  apply IsSES.of_app
  intro A
  refine ((X.obj A).isSES_posLaur.map Pro.const).of_iso (.refl _)
    (Pro.mapConstIso _ _).symm (Pro.mapConstIso _ _).symm (Category.id_comp _) ?_
  change (Pro.mapConstIso _ _).inv ≫ (Pro.mapNatTrans _).app (Pro.const.obj _) = _
  rw [Pro.mapNatTrans_const, Iso.inv_hom_id_assoc]
  rfl


variable {X : Subtype p ⥤ Band C} {s : RootStrict X}

theorem isIso_dup_impl (h : s.Basic) (k : s.Insert ℓ bw) (speed : BandSpeed X)
    (stage : Stage b ℓ p) (J : Finset ι) (axes : (↑J : Set ι) ⊆ b.axes)
    (A : FaceLimit ((X ⋙ Band.laurFunctor C) ⋙ Pro.const))
    (d i : ℤ) (size : i - d + 2 ≤ J.card) :
    IsIso ((Pro.mapNatTrans (Ind.mapNatTrans Pro.dup)).app
      (((faceCochain d J).obj A.diagram).homology i)) := by
  apply face_dup_of_iso
  rw [← fl_whiskerLeft]
  have reg :=
    ((Filtered.tests12 (filtered_basic h) (filtered_insert k)).stable stage).regular.post
      (Ind.yoneda ⋙ Pro.const)
  have sub := h.subdivision_impl.post Pro.const
  let P := FaceLimit.chosen stage.domain reg.subdiv
  have e := P.isSES (A.post _) (A.post _) reg (sub.post _) (sub.post _) (isSES_pι X)
  have v := Filtered.vanishing (filtered_basic h) (filtered_insert k) (filtered_speed s speed)
    stage J axes (Ind.yoneda ⋙ Pro.const) (.refl _) P d
  exact hom_iso (face_ses d J e) (v _ (by omega)) (v _ (by omega))


end RootStrict

end BSD.P4.Tail

end OAI.NumberTheory.BirchSwinnertonDyer

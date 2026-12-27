module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.IndBasic
import OAI.NumberTheory.BirchSwinnertonDyer.All
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ModuleEmbedding.Opposite


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe u v

section

variable {C : Type u} [Category.{v} C] [Abelian C]


omit [Abelian C] in
private lemma iso_ind {D : Type*} [Category* D] {F G : Ind C ⥤ D}
    [PreservesFilteredColimitsOfSize.{v,v} F] [PreservesFilteredColimitsOfSize.{v,v} G]
    (t : F ⟶ G) (h : ∀ A, IsIso (t.app (Ind.yoneda.obj A))) :
    IsIso t := by
  let s := Functor.whiskerLeft Ind.yoneda t
  have : ∀ X, IsIso (s.app X) := h
  have := NatIso.isIso_of_isIso_app s
  have e : t = (Ind.liftNatIso (asIso s)).hom :=
    Ind.natTrans_ext (by intro; rw [Ind.liftNatIso_hom_app]; rfl)
  rw [e]
  infer_instance

omit [Abelian C] in
set_option backward.isDefEq.respectTransparency false in
private lemma ff {D : Type*} [Category.{max u (v+1)} D]
    (F : Ind C ⥤ D) [PreservesFilteredColimitsOfSize.{v,v} F]
    [(Ind.yoneda ⋙ F).Full] [(Ind.yoneda ⋙ F).Faithful]
    [compact : ∀ A, PreservesFilteredColimitsOfSize.{v,v}
      (coyoneda.obj (.op (F.obj (Ind.yoneda.obj A))))] :
    F.Full ∧ F.Faithful := by
  have step (A : C) (X : Ind C) :
      Function.Bijective (F.map : (Ind.yoneda.obj A ⟶ X) → _) := by
    let t : coyoneda.obj (.op (Ind.yoneda.obj A)) ⋙ uliftFunctor.{max u (v+1)} ⟶
        F ⋙ coyoneda.obj (.op (F.obj (Ind.yoneda.obj A))) :=
      { app := fun _ ↦ ↾(fun x ↦ F.map x.down)
        naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ => F.map_comp _ _ }
    have : IsIso t := by
      apply iso_ind
      intro B
      apply (CategoryTheory.isIso_iff_bijective _).2
      apply Function.Bijective.comp _ Equiv.ulift.bijective
      apply (Function.Bijective.of_comp_iff _ (g := Ind.yoneda.map)
        ⟨Ind.yoneda.map_injective, Ind.yoneda.map_surjective⟩).mp
      exact ⟨(Ind.yoneda ⋙ F).map_injective, (Ind.yoneda ⋙ F).map_surjective⟩
    exact (Function.Bijective.of_comp_iff _ Equiv.ulift.bijective).mp
      ((CategoryTheory.isIso_iff_bijective (t.app X)).mp ((asIso t).app X).isIso_hom)
  constructor
  · constructor
    intro X Y f
    let d := X.presentationCocone
    choose l hl using fun i ↦ (step _ Y).2 (F.map (d.ι.app i) ≫ f)
    let e : Cocone (X.presentation.F ⋙ Ind.yoneda) :=
      { pt := Y, ι :=
          { app := l
            naturality := by
              intro i j a
              erw [Functor.const_obj_map, Category.comp_id]
              apply (step _ _).1
              erw [F.map_comp, hl, hl, ← F.map_comp_assoc, d.w] } }
    let h := X.presentationIsColimit
    refine ⟨h.desc e, ?_⟩
    apply (isColimitOfPreserves F h).hom_ext
    intro i
    change F.map _ ≫ _ = _
    rw [← F.map_comp, h.fac]
    exact hl i
  · constructor
    intro X Y f g h
    apply X.presentationIsColimit.hom_ext
    intro i
    apply (step _ _).1
    rw [F.map_comp, F.map_comp, h]

/-- Enlarge universe. -/
private lemma enlarge (C : Type u) [Category.{v} C] [Abelian C] :
    ∃ G : Ind C ⥤ Ind (AsSmall.{max u (v+1)} C), G.Full ∧ G.Faithful ∧
      PreservesFiniteLimits G ∧ PreservesColimitsOfSize.{v,v} G := by
  let D := AsSmall.{max u (v+1)} C
  let e : C ≌ D := AsSmall.equiv
  have : HasColimitsOfSize.{v,v} (Ind D) :=
    hasColimitsOfSizeShrink.{v,v,max u (v+1),max u (v+1)} _
  have : AB5OfSize.{v,v} (Ind D) :=
    AB5OfSize_shrink.{v,v,max u (v+1),max u (v+1)} _
  let g := e.functor ⋙ Ind.yoneda
  let G := Ind.extension g
  let r := Ind.yonedaCompExtensionIso g
  let l := (Functor.FullyFaithful.ofFullyFaithful g).ofIso r.symm
  have := l.full
  have := l.faithful
  have (A : C) : PreservesFilteredColimitsOfSize.{v,v}
      (coyoneda.obj (.op (G.obj (Ind.yoneda.obj A)))) := by
    have : PreservesFilteredColimitsOfSize.{v,v}
        (coyoneda.obj (.op (g.obj A))) :=
      preservesFilteredColimitsOfSize_shrink.{v,max u (v+1),v,max u (v+1)}
        (coyoneda.obj (.op (Ind.yoneda.obj (e.functor.obj A))))
    constructor
    intro J _ _
    exact preservesColimitsOfShape_of_natIso (coyoneda.mapIso (r.app A).op)
  have h := ff G
  exact ⟨G,h.1,h.2,inferInstance,preservesColimits_of_finite_and_filtered G⟩

end

open scoped ZeroObject
open Abelian.IsGrothendieckAbelian

/-- On pro-categories we can take an embedding preserving limits. -/
public theorem pro_preserve (C : Type u) [Category.{v} C] [Abelian C] :
    PreservesLimitsOfSize.{v,v} (embedding (Pro C)) := by
  obtain ⟨G,_,_,_,_⟩ := enlarge Cᵒᵖ
  let e : Pro C ≌ AsSmall.{max u (v+1)} (Pro C) := AsSmall.equiv
  have := preservesLimitsOfSize_op.{v,v} G
  have := preservesFiniteColimits_op G
  have : Nonempty (AsSmall.{max u (v+1)} (Pro C)) :=
    ⟨e.functor.obj (Pro.const.obj 0)⟩
  let J := e.inverse ⋙ G.op
  let R := OppositeModuleEmbedding.EmbeddingRing J
  let H := OppositeModuleEmbedding.embedding J
  have : PreservesLimits H := by
    unfold H OppositeModuleEmbedding.embedding
    exact preservesLimits_preadditiveCoyonedaObj _
  have := preservesLimitsOfSize_shrink.{v,max u (v+1),v,max u (v+1)} H
  let F := e.functor ⋙ J ⋙ H
  have : PreservesLimitsOfSize.{v,v} F := by infer_instance
  have : F.Full := by infer_instance
  have : F.Faithful := by infer_instance
  have : PreservesFiniteColimits F := by infer_instance
  exact tries_limits (Pro C) R F

public theorem pro_limits (C : Type u) [Category.{v} C] [Abelian C] :
    PreservesLimitsOfSize.{0,0} (embedding (Pro C)) := by
  have := pro_preserve C
  exact preservesLimitsOfSize_shrink.{0,v,0,v} _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM

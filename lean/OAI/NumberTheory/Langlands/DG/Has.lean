module

public import OAI.NumberTheory.Langlands.DG.ShapeDiagram.Marks
public import OAI.NumberTheory.Langlands.DG.ShapeCat
public import Mathlib.CategoryTheory.Limits.HasLimits

/-! Cocompleteness for shapes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory Limits

namespace ShapeDiagram

variable {J : Type} [SmallCategory J] (F : J ⥤ Shape)

abbrev ofFunctor : ShapeDiagram where
  I := J
  K := F.obj
  E i := Σ j, i ⟶ j
  t e := e.1
  f e := (F.map e.2).raw

def cocone : Cocone F where
  pt := (ofFunctor F).colim
  ι := {
    app := (ofFunctor F).inc
    naturality := by
      intro i j f
      change ((ofFunctor F).inc j).comp (F.map f) = (ofFunctor F).inc i
      exact Shape.Hom.raw_injective ((ofFunctor F).inc_glue ⟨_,f⟩)
  }

def isColimit : IsColimit (cocone F) where
  desc s := (ofFunctor F).bind s.ι.app (by
    rintro i ⟨j,f⟩
    exact congrArg Shape.Hom.raw (s.w f))
  fac s j := (ofFunctor F).bind_inc s.ι.app _ j
  uniq s m h := (ofFunctor F).uniq_inc fun i =>
    (h i).trans ((ofFunctor F).bind_inc s.ι.app _ i).symm

end ShapeDiagram

theorem hasColimits_shape : HasColimitsOfSize.{0,0} Shape :=
  ⟨fun {_ _} => ⟨fun {F} =>
    ⟨⟨⟨ShapeDiagram.cocone F, ShapeDiagram.isColimit F⟩⟩⟩⟩⟩

end OAI.NumberTheory.Langlands.DG

import OAI.CategoryTheory.DG.DerivedBimodule.Strictification
import OAI.CategoryTheory.FilteredDG.CofibrationsAndLifting
import OAI.CategoryTheory.FilteredDG.IndexedFiltered

/-!
An indexed family of marked objects determines a map from the coproduct of one tensor unit per
index.
-/

namespace OAI.CategoryTheory.FilteredDG.IndexedFiltered

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Limits DG DG.DerivedBimodule

variable {c : GradingBounds} {I : Type}

abbrev markedObjects (c : GradingBounds) (I : Type) : FilteredCat c :=
  ∐ fun _ : I => FilteredCat.unitObj c

namespace MarkedObjects

def point (X : IndexedFiltered c I) : markedObjects c I ⟶ X.filteredCat :=
  Sigma.desc (fun i => FilteredCat.point (X.markedObj i))

def toUnder : IndexedFiltered c I ⥤ Under (markedObjects c I) where
  obj X := Under.mk (point X)
  map f := Under.homMk f.underlying (by
    change point _ ≫ _ = point _
    apply Sigma.hom_ext
    intro i
    rw [point, point, Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact FilteredCat.unitObj_ext (f.preservesMarks i))
  map_id _ := Under.UnderMorphism.ext rfl
  map_comp _ _ := Under.UnderMorphism.ext rfl

def ofUnder : Under (markedObjects c I) ⥤ IndexedFiltered c I where
  obj X := ⟨X.right, fun i => (Sigma.ι _ i ≫ X.hom).underlying.obj ()⟩
  map {_ Y} f := ⟨f.right, fun i =>
    congrArg (fun g : markedObjects c I ⟶ Y.right => (Sigma.ι _ i ≫ g).underlying.obj ()) (Under.w f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def comparison : toUnder (c := c) (I := I) ⋙ ofUnder ⟶ 𝟭 _ where
  app X := ⟨𝟙 X.filteredCat, fun i => by
    change (Sigma.ι _ i ≫ point X).underlying.obj () = X.markedObj i
    rw [point, Sigma.ι_comp_desc]
    rfl⟩
  naturality _ _ _ := rfl

lemma homotopical_ofUnder : Homotopical (ofUnder (c := c) (I := I)) :=
  fun _ _ _ h => weakEq_of h

def coverage : HomotopyRetract (IndexedFiltered c I) (Under (markedObjects c I)) where
  inclusion := restrictObjects ⋙ toUnder
  retraction := ofUnder
  inclusion_homotopical := homotopical_markedSubcat
  retraction_homotopical := homotopical_ofUnder
  aug := Functor.whiskerLeft restrictObjects comparison ≫ markedInclNat
  weakEq := fun X => WeakEq.comp (weakEq_of (WeakEq.id (markedSubcat.obj X))) (weakEq_markedIncl X)

end MarkedObjects

instance : HasCofModel (IndexedFiltered c I) :=
  ⟨Under (markedObjects c I), _, _, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨MarkedObjects.coverage⟩⟩

end

end OAI.CategoryTheory.FilteredDG.IndexedFiltered

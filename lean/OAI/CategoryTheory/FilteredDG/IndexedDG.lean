import OAI.CategoryTheory.DG.DerivedBimodules

/-!
An indexed family of objects in a DG category determines Hom complexes between the marked objects. A
single marked object determines an endomorphism algebra.
-/

/-! ## Many-pointed DG categories -/

namespace OAI.CategoryTheory.FilteredDG

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG DG

/-- DG category with distinguished list of objects. -/
structure IndexedDG (I : Type) where
  cat : DG.DGCat
  markedObj : I → cat.Obj

namespace IndexedDG

variable {I J : Type}

structure Map (X Y : IndexedDG I) where
  underlying : X.cat ⟶ Y.cat
  preservesMarks (i : I) : underlying.obj (X.markedObj i) = Y.markedObj i

variable {X Y Z : IndexedDG I}

private lemma Map.ext {f g : Map X Y} (h : f.underlying = g.underlying) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (IndexedDG I) where
  Hom := Map
  id X := ⟨𝟙 X.cat, fun _ => rfl⟩
  comp f g := ⟨f.underlying ≫ g.underlying, fun i =>
    (congrArg g.underlying.obj (f.preservesMarks i)).trans (g.preservesMarks i)⟩
  id_comp f := Map.ext (Category.id_comp f.underlying)
  comp_id f := Map.ext (Category.comp_id f.underlying)
  assoc f g h := Map.ext (Category.assoc f.underlying g.underlying h.underlying)

theorem ext {f g : X ⟶ Y} (h : f.underlying = g.underlying) : f = g := Map.ext h

def forget : IndexedDG I ⥤ DG.DGCat where
  obj := cat
  map f := f.underlying
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget (I := I)).Faithful := ⟨ext⟩

/-- The full DG category on stops. -/
abbrev dg (X : IndexedDG I) : Morita.IndexedCategory I :=
  (Morita.IndexedCategory.ofCategory X.cat).restrict X.markedObj

def fiber (i j : I) : IndexedDG I ⥤ Cochain where
  obj X := X.dg.homComplex i j
  map f := DGCat.on f.underlying (f.preservesMarks i) (f.preservesMarks j)
  map_id _ := rfl
  map_comp f g := (DGCat.on_comp f.underlying g.underlying (f.preservesMarks i) (f.preservesMarks j)
    (g.preservesMarks i) (g.preservesMarks j)).symm

instance : Relative (IndexedDG I) := Relative.detect
  (fun ij : I×I => fiber ij.1 ij.2)

lemma weakEq {f : X ⟶ Y} : WeakEq f ↔ ∀ i j, WeakEq ((fiber i j).map f) :=
  ⟨fun h i j => h (i, j), fun h ij => h ij.1 ij.2⟩

/-- Reindex stops. -/
def reindex (s : J → I) : IndexedDG I ⥤ IndexedDG J where
  obj X := ⟨X.cat, X.markedObj ∘ s⟩
  map f := ⟨f.underlying, fun j => f.preservesMarks (s j)⟩
  map_id _ := ext rfl
  map_comp _ _ := ext rfl

/-- Full DG category on stops, as a functor. -/
def markedSubcat : IndexedDG I ⥤ DG.DGCat where
  obj X := X.dg.toCategory
  map f :=
    { obj := id
      map := fun i j => (fiber i j).map f
      map_comp := DGCat.on_mul f.underlying (f.preservesMarks _) (f.preservesMarks _) (f.preservesMarks _)
      map_unit := fun i => DGCat.on_unit _ (f.preservesMarks i) }
  map_id _ := rfl
  map_comp f g :=
    DGCat.hom_ext (fun _ => rfl) (fun i j => (fiber i j).map_comp f g)

abbrev atMarkedSubcat (f : X ⟶ Y) : Morita.DGFunctor X.dg Y.dg := markedSubcat.map f

/-- Endomorphisms of the single stop. -/
def endAlgebra : IndexedDG Unit ⥤ Morita.DGAlgebra where
  obj := dg
  map f := atMarkedSubcat f
  map_id X := markedSubcat.map_id X
  map_comp f g := markedSubcat.map_comp f g

lemma weakEq_endAlgebra {X Y : IndexedDG Unit} (f : X ⟶ Y) :
    WeakEq (endAlgebra.map f) ↔ WeakEq f :=
  ⟨fun h _ => h, fun h => h ((), ())⟩

lemma homotopical_endAlgebra : Homotopical endAlgebra :=
  fun _ _ f => (weakEq_endAlgebra f).mpr

end IndexedDG

end

end OAI.CategoryTheory.FilteredDG

module
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Applying a functor to a complex

Comparison isomorphisms on cycles and homology. These use the mathlib
definitions for short complexes. We also supply the compatibility with
the canonical morphism from cycles to homology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits
variable {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]

namespace CategoryTheory.ShortComplex
open _root_.CategoryTheory.ShortComplex

variable (S : ShortComplex C) (F : C ⥤ D)
variable [F.PreservesZeroMorphisms] [S.HasHomology] [(S.map F).HasHomology]
variable [F.PreservesLeftHomologyOf S]

@[reassoc]
lemma mapHomologyIso_hom_π :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let L := S.homologyData.left
  rw [L.mapHomologyIso_eq F, L.mapCyclesIso_eq F,
    Iso.trans_hom, Iso.trans_hom, (L.map F).homologyπ_comp_homologyIso_hom_assoc, Category.assoc]
  apply congrArg
  exact (F.map_comp _ _).symm.trans <|
    (congrArg F.map L.π_comp_homologyIso_inv).trans (F.map_comp _ _)

@[reassoc]
lemma mapHomologyIso_inv_π :
    F.map S.homologyπ ≫ (S.mapHomologyIso F).inv =
      (S.mapCyclesIso F).inv ≫ (S.map F).homologyπ := by
  rw [← cancel_epi (S.mapCyclesIso F).hom, ← mapHomologyIso_hom_π_assoc,
    Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

end CategoryTheory.ShortComplex

namespace HomologicalComplex
open _root_.HomologicalComplex
variable [CategoryWithHomology C] [CategoryWithHomology D]

variable {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c)
variable (F : C ⥤ D) [F.PreservesZeroMorphisms] (i : ι)
variable [F.PreservesHomology]

-- At instances transparency, the degree-`i` term of `(F.mapHomologicalComplex c).obj K`
-- reduces to `F.obj (K.X i)`. Either form works in the `iCycles` lemmas below.
/-- An exact functor commutes with cycles. -/
def mapCyclesIso : ((F.mapHomologicalComplex c).obj K).cycles i ≅ F.obj (K.cycles i) :=
  (K.sc i).mapCyclesIso F

/-- An exact functor commutes with homology. -/
def mapHomologyIso : ((F.mapHomologicalComplex c).obj K).homology i ≅ F.obj (K.homology i) :=
  (K.sc i).mapHomologyIso F

@[reassoc]
lemma mapCyclesIso_hom_iCycles :
    (K.mapCyclesIso F i).hom ≫ F.map (K.iCycles i) =
      ((F.mapHomologicalComplex c).obj K).iCycles i :=
  (K.sc i).mapCyclesIso_hom_iCycles F

@[reassoc]
lemma mapCyclesIso_inv_iCycles :
    (K.mapCyclesIso F i).inv ≫ ((F.mapHomologicalComplex c).obj K).iCycles i =
      F.map (K.iCycles i) := by
  rw [← mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]

@[reassoc]
lemma mapHomologyIso_hom_π :
    ((F.mapHomologicalComplex c).obj K).homologyπ i ≫ (K.mapHomologyIso F i).hom =
      (K.mapCyclesIso F i).hom ≫ F.map (K.homologyπ i) :=
  (K.sc i).mapHomologyIso_hom_π F

@[reassoc]
lemma mapHomologyIso_inv_π :
    F.map (K.homologyπ i) ≫ (K.mapHomologyIso F i).inv =
      (K.mapCyclesIso F i).inv ≫ ((F.mapHomologicalComplex c).obj K).homologyπ i :=
  (K.sc i).mapHomologyIso_inv_π F

variable {K} {L : HomologicalComplex C c}

@[reassoc]
lemma mapCyclesIso_hom_naturality (f : K ⟶ L) :
    cyclesMap ((F.mapHomologicalComplex c).map f) i ≫ (L.mapCyclesIso F i).hom =
      (K.mapCyclesIso F i).hom ≫ F.map (cyclesMap f i) :=
  ShortComplex.mapCyclesIso_hom_naturality ((shortComplexFunctor _ _ _).map f) F

@[reassoc]
lemma mapCyclesIso_inv_naturality (f : K ⟶ L) :
    F.map (cyclesMap f i) ≫ (L.mapCyclesIso F i).inv =
      (K.mapCyclesIso F i).inv ≫ cyclesMap ((F.mapHomologicalComplex c).map f) i :=
  ShortComplex.mapCyclesIso_inv_naturality ((shortComplexFunctor _ _ _).map f) F

@[reassoc]
lemma mapHomologyIso_hom_naturality (f : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫ (L.mapHomologyIso F i).hom =
      (K.mapHomologyIso F i).hom ≫ F.map (homologyMap f i) :=
  ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ _ _).map f) F

@[reassoc]
lemma mapHomologyIso_inv_naturality (f : K ⟶ L) :
    F.map (homologyMap f i) ≫ (L.mapHomologyIso F i).inv =
      (K.mapHomologyIso F i).inv ≫ homologyMap ((F.mapHomologicalComplex c).map f) i :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ _).map f) F

end HomologicalComplex

end OAI.NumberTheory.BirchSwinnertonDyer

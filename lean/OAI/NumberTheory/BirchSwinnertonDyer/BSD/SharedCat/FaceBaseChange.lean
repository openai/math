module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.FaceMap.FaceMapWith
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.BaseChange

/-!
# Realization and restriction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

namespace Cell.FaceMap

variable {ι κ : Type*} [Preorder ι] [Preorder κ]
variable {c : Cell ι} {d : Cell κ} (f : FaceMap c d)
variable (F : C ⥤ D) [F.Additive]

section
variable [c.HasCochain C] [d.HasCochain C] [c.HasCochain D] [d.HasCochain D]
variable {X : κ ⥤ C} {Y : ι ⥤ C}

lemma compare_resWith (a : f.functor ⋙ X ⟶ Y) :
    (F.mapHomologicalComplex _).map (f.resWith a) ≫ c.cochainComparison F Y =
    d.cochainComparison F X ≫
      f.resWith (X:=X ⋙ F) (Functor.whiskerRight a F) := by
  ext n
  apply π_ext
  intro i _
  rw [comp_f, Category.assoc, cochainComparison_π,
    comp_f, Category.assoc, resWith_π, cochainComparison_π_assoc]
  change F.map _ ≫ F.map _ = _ ≫ F.map _
  rw [← F.map_comp, ← F.map_comp, resWith_π]

lemma compare_res (X : κ ⥤ C) :
    (F.mapHomologicalComplex _).map (f.res X) ≫
      c.cochainComparison F (f.functor ⋙ X) =
    d.cochainComparison F X ≫ f.res (X ⋙ F) := by
  ext n
  apply π_ext
  intro i _
  erw [comp_f, Category.assoc, cochainComparison_π, comp_f, Category.assoc]
  erw [res_π, cochainComparison_π]
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp, res_π]

end

variable [HasLimitsOfShape (Discrete ι) C] [HasLimitsOfShape (Discrete κ) C]
  [HasLimitsOfShape (Discrete ι) D] [HasLimitsOfShape (Discrete κ) D]

lemma compare_totalRes (X : ChDiagram κ C) :
    (F.mapHomologicalComplex _).map (f.totalRes X) ≫
      c.totalComparison F (f.functor ⋙ X) =
    d.totalComparison F X ≫ f.totalRes (X ⋙ F.mapHomologicalComplex _) := by
  ext n
  apply totalπ_ext
  intro q i _
  erw [comp_f, Category.assoc, totalComparison_totalπ, comp_f, Category.assoc,
    totalRes_totalπ, totalComparison_totalπ]
  change F.map _ ≫ F.map _ = _
  rw [← F.map_comp, totalRes_totalπ]

end Cell.FaceMap

namespace faceCochain

variable {ι : Type*} [LinearOrder ι] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
variable (d : ℤ) (J : Finset ι) (F : C ⥤ D) [F.Additive]

/-- Realization of face cochains. -/
def post (X : Finset ι ⥤ C) :
    (F.mapHomologicalComplex _).obj ((faceCochain d J).obj X) ≅
      (faceCochain d J).obj (X ⋙ F) :=
  ((simplex J).offset d).cochainIso F (faceIncl J ⋙ X)

lemma post_hom_π (X : Finset ι ⥤ C) (n) (s : Faces J) :
    (post d J F X).hom.f n ≫ π d J (X ⋙ F) n s = F.map (π d J X n s) :=
  ((simplex J).offset d).cochainComparison_π F (faceIncl J ⋙ X) n s

lemma post_inv_π (X : Finset ι ⥤ C) (n) (s : Faces J) :
    (post d J F X).inv.f n ≫ F.map (π d J X n s) = π d J (X ⋙ F) n s :=
  ((simplex J).offset d).cochainIso_inv_π F (faceIncl J ⋙ X) n s

lemma post_naturality {X Y : Finset ι ⥤ C} (f : X ⟶ Y) :
    (F.mapHomologicalComplex _).map ((faceCochain d J).map f) ≫ (post d J F Y).hom =
      (post d J F X).hom ≫ (faceCochain d J).map (Functor.whiskerRight f F) :=
  ((simplex J).offset d).cochainComparison_naturality F (Functor.whiskerLeft (faceIncl J) f)

lemma post_res {I} (h : I ⊆ J) (X : Finset ι ⥤ C) :
    (F.mapHomologicalComplex _).map ((faceRes d h).app X) ≫ (post d I F X).hom =
      (post d J F X).hom ≫ (faceRes d h).app (X ⋙ F) :=
  ((simplexFaceMap h).offset d).compare_res F (faceIncl J ⋙ X)

lemma post_natTrans (X : Finset ι ⥤ C) {G : C ⥤ D} [G.Additive] (τ : F ⟶ G) :
    (τ.mapHomologicalComplex _).app ((faceCochain d J).obj X) ≫ (post d J G X).hom =
      (post d J F X).hom ≫ (faceCochain d J).map (Functor.whiskerLeft X τ) :=
  ((simplex J).offset d).cochainComparison_natTrans F (faceIncl J ⋙ X) τ

lemma post_comp (X : Finset ι ⥤ C)
    {E : Type*} [Category* E] [Preadditive E] [HasFiniteBiproducts E]
    (G : D ⥤ E) [G.Additive] :
    (post d J (F ⋙ G) X).hom =
      (G.mapHomologicalComplex _).map (post d J F X).hom ≫ (post d J G (X ⋙ F)).hom :=
  ((simplex J).offset d).cochainComparison_comp F G (faceIncl J ⋙ X)

end faceCochain

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

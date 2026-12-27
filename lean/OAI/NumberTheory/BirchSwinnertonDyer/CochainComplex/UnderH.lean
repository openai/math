module
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.OverH

/-!
# Maps on cohomology under exact functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X X' : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}
  (f : Y ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X)

/-- Map on cohomology under an exact functor. -/
def underH (i : ℤ) : Y.homology i ⟶ F.obj (X.homology i) :=
  homologyMap f i ≫ (X.mapHomologyIso F i).hom

instance [QuasiIso f] (i : ℤ) : IsIso (underH F f i) := by
  unfold underH
  infer_instance

@[reassoc]
lemma underH_pre (g : Y' ⟶ Y) (i : ℤ) :
    homologyMap g i ≫ underH F f i = underH F (g ≫ f) i := by
  rw [underH, underH, homologyMap_comp, Category.assoc]

@[reassoc]
lemma underH_post (g : X ⟶ X') (i : ℤ) :
    underH F f i ≫ F.map (homologyMap g i) =
      underH F (f ≫ (F.mapHomologicalComplex _).map g) i := by
  rw [underH, underH, homologyMap_comp, Category.assoc, Category.assoc,
    mapHomologyIso_hom_naturality]


@[reassoc]
lemma underH_square (f' : Y' ⟶ (F.mapHomologicalComplex _).obj X')
    (u : Y ⟶ Y') (v : X ⟶ X')
    (h : u ≫ f' = f ≫ (F.mapHomologicalComplex _).map v)
    (i : ℤ) :
    homologyMap u i ≫ underH F f' i =
      underH F f i ≫ F.map (homologyMap v i) := by
  rw [underH_pre, underH_post, h]

lemma underH_id (i : ℤ) :
    underH F (𝟙 ((F.mapHomologicalComplex _).obj X)) i = (X.mapHomologyIso F i).hom := by
  rw [underH, homologyMap_id, Category.id_comp]

@[reassoc]
lemma underH_overH (g : (F.mapHomologicalComplex _).obj X ⟶ Y') (i : ℤ) :
    underH F f i ≫ overH F g i = homologyMap (f ≫ g) i := by
  rw [underH, overH, Category.assoc, Iso.hom_inv_id_assoc, homologyMap_comp]

@[reassoc]
lemma overH_underH (g : (F.mapHomologicalComplex _).obj X' ⟶ Y) (v : X' ⟶ X)
    (h : g ≫ f = (F.mapHomologicalComplex _).map v) (i : ℤ) :
    overH F g i ≫ underH F f i = F.map (homologyMap v i) := by
  rw [underH, overH_post_assoc, h, overH, Category.assoc,
    mapHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

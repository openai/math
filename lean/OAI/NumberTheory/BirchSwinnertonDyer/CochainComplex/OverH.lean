module
public import OAI.NumberTheory.BirchSwinnertonDyer.MapIso
public import OAI.NumberTheory.BirchSwinnertonDyer.ClassesHom

/-!
# Maps on cohomology over exact functors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section
variable (X : CochainComplex C ℤ) {A : C} (i : ℤ)
    (x : A ⟶ X.X i) (hx : x ≫ X.d i (i+1) = 0)

omit [PreservesFiniteColimits F] in
include hx in
lemma cycleHom_mapFunctor :
    F.map x ≫ ((F.mapHomologicalComplex _).obj X).d i (i+1) = 0 := by
  rw [Functor.mapHomologicalComplex_obj_d, ← F.map_comp, hx, F.map_zero]

@[reassoc]
lemma map_clsHom :
    F.map (X.clsHom i x hx) ≫ (X.mapHomologyIso F i).inv =
      clsHom ((F.mapHomologicalComplex _).obj X) i (F.map x)
        (cycleHom_mapFunctor F X i x hx) := by
  unfold clsHom
  rw [F.map_comp, Category.assoc, mapHomologyIso_inv_π, ← Category.assoc]
  congr 1
  rw [← cancel_mono (((F.mapHomologicalComplex _).obj X).iCycles i),
    Category.assoc, mapCyclesIso_inv_iCycles, ← F.map_comp,
    liftCycles_i, liftCycles_i]

end

variable {X X' : CochainComplex C ℤ} {Y Y' : CochainComplex D ℤ}
  (f : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ Y)

/-- Map on cohomology over an exact functor. -/
def overH (i : ℤ) : F.obj (X.homology i) ⟶ Y.homology i :=
  (X.mapHomologyIso F i).inv ≫ homologyMap f i

instance [QuasiIso f] (i : ℤ) : IsIso (overH F f i) := by
  unfold overH
  infer_instance

omit [PreservesFiniteColimits F] in
lemma cycleHom_over {A : C} (i : ℤ)
    (x : A ⟶ X.X i) (hx : x ≫ X.d i (i+1) = 0) :
    (F.map x ≫ f.f i) ≫ Y.d i (i+1) = 0 :=
  cycleHom_map _ i f _ (cycleHom_mapFunctor F X i x hx)

@[reassoc]
lemma map_clsHom_overH {A : C} (i : ℤ)
    (x : A ⟶ X.X i) (hx : x ≫ X.d i (i+1) = 0) :
    F.map (X.clsHom i x hx) ≫ overH F f i =
      Y.clsHom i (F.map x ≫ f.f i) (cycleHom_over F f i x hx) := by
  rw [overH, map_clsHom_assoc, clsHom_homologyMap]

omit [Abelian D] [PreservesFiniteLimits F] in
lemma hom_ext_map_clsHom (i : ℤ) {B : D}
    {a b : F.obj (X.homology i) ⟶ B}
    (h : ∀ (A : C) (x : A ⟶ X.X i) (hx : x ≫ X.d i (i+1) = 0),
      F.map (X.clsHom i x hx) ≫ a = F.map (X.clsHom i x hx) ≫ b) : a = b := by
  rw [← cancel_epi (F.map (X.homologyπ i)), ← clsHom_iCycles]
  exact h ..

@[reassoc]
lemma overH_post (g : Y ⟶ Y') (i : ℤ) :
    overH F f i ≫ homologyMap g i = overH F (f ≫ g) i := by
  rw [overH, overH, homologyMap_comp, Category.assoc]

@[reassoc]
lemma overH_pre (g : X' ⟶ X) (i : ℤ) :
    F.map (homologyMap g i) ≫ overH F f i =
      overH F ((F.mapHomologicalComplex _).map g ≫ f) i := by
  rw [overH, mapHomologyIso_inv_naturality_assoc, ← homologyMap_comp, overH]

@[reassoc]
lemma overH_nat (G : C ⥤ D) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (α : G ⟶ F) (i : ℤ) :
    α.app (X.homology i) ≫ overH F f i =
      overH G ((NatTrans.mapHomologicalComplex α _).app X ≫ f) i := by
  apply hom_ext_map_clsHom
  intro A x hx
  rw [α.naturality_assoc, map_clsHom_overH, comp_clsHom, map_clsHom_overH]
  apply clsHom_congr
  rw [comp_f, NatTrans.mapHomologicalComplex_app_f, α.naturality_assoc]

@[reassoc]
lemma overH_square (f' : (F.mapHomologicalComplex _).obj X' ⟶ Y')
    (u : X ⟶ X') (v : Y ⟶ Y')
    (h : (F.mapHomologicalComplex _).map u ≫ f' = f ≫ v)
    (i : ℤ) :
    F.map (homologyMap u i) ≫ overH F f' i =
      overH F f i ≫ homologyMap v i := by
  rw [overH_pre, overH_post, h]

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

set_option backward.isDefEq.respectTransparency false in
lemma overH_comp {E : Type*} [Category* E] [Abelian E]
    (G : D ⥤ E) [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    {Z : CochainComplex E ℤ} (g : (G.mapHomologicalComplex _).obj Y ⟶ Z) (i : ℤ) :
    overH (F ⋙ G) ((G.mapHomologicalComplex _).map f ≫ g) i =
      G.map (overH F f i) ≫ overH G g i := by
  apply hom_ext_map_clsHom
  intro A x hx
  rw [map_clsHom_overH, Functor.comp_map F G (X.clsHom i x hx), ← Category.assoc, ← G.map_comp,
    map_clsHom_overH, map_clsHom_overH]
  apply clsHom_congr
  rw [comp_f, G.map_comp, Category.assoc]
  rfl

lemma overH_id (i : ℤ) :
    overH F (𝟙 ((F.mapHomologicalComplex _).obj X)) i = (X.mapHomologyIso F i).inv := by
  rw [overH, homologyMap_id, Category.comp_id]

lemma overH_identity (u : X ⟶ X') (i : ℤ) :
    overH (𝟭 C) u i = homologyMap u i := by
  apply hom_ext_map_clsHom
  intro A x hx
  rw [map_clsHom_overH]
  exact (X.clsHom_homologyMap i x hx u).symm

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex

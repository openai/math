module

public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.DG.StableDiag

/-!
# Diagram restriction as a module functor
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

theorem Aligned.sq {C : Type*} [Category C] {x y X Y : C} {f : x ⟶ y} {g : X ⟶ Y}
    (h : Aligned f g) (e : x = X) (e' : y = Y) :
    f ≫ CategoryTheory.eqToHom e' = CategoryTheory.eqToHom e ≫ g := by
  cases h
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

variable {D E : DGCat.{0}} {A : Ac.{0}} [Tensor A]

namespace Play

variable (S : Play D A) (T : Play E A)

/-- Strict module comparison. -/
structure Tight (F : D.Obj ⥤ E.Obj) : Prop where
  obj (X : D.Obj) (a) : (T.obj a).ob (F.obj X) = F.obj ((S.obj a).ob X)
  map {X Y : D.Obj} {a b} (f : X ⟶ Y) (u : Mor a b) :
    Aligned (T.actMap (F.map f) u) (F.map (S.actMap f u))
  assoc (X : D.Obj) (a b) :
    Aligned (atV (T.assoc a b).hom (F.obj X)) (F.map (atV (S.assoc a b).hom X))
  unit (X : D.Obj) :
    Aligned (atV T.unit.hom (F.obj X)) (F.map (atV S.unit.hom X))

variable {S T} {F : D.Obj ⥤ E.Obj} (h : Tight S T F)

def Tight.iso (X : D.Obj) (a : A) := eqToIso (h.obj X a)


theorem Tight.assoc' (X : D.Obj) (a b : A) :
    T.actMap (h.iso X a).hom (aid b) ≫ (h.iso _ _).hom ≫ F.map (atV (S.assoc a b).hom X) =
      atV (T.assoc a b).hom (F.obj X) ≫ (h.iso X _).hom := by
  rw [actMap_aid, Tight.iso, eqToIso.hom, eqToHom_map,
    Tight.iso, eqToIso.hom, ← Category.assoc, eqToHom_trans]
  exact ((h.assoc X a b).sq _ (h.obj X _)).symm

theorem Tight.unit' (X : D.Obj) :
    (h.iso X _).hom ≫ F.map (atV S.unit.hom X) = atV T.unit.hom (F.obj X) :=
  ((h.unit X).sq (h.obj X _) rfl).symm.trans (Category.comp_id _)

/-- Module compatibility when using tight comparisons. -/
def Tight.modData [Stable D] [Stable E] [F.Additive] :
    S.action.ModData T.action (acFunctor F) where
  move X a := acIso (h.iso X a)
  natural := fun {X Y a b} f u =>
    (@Tight.map _ _ _ _ S T F h X Y a b f u).sq (h.obj X a) (h.obj Y b)
  assoc X a b := h.assoc' X a b
  unit X := h.unit' X

variable (S) (K : Shape)

lemma tight_vert (i : K.Obj) : (S.post K).Tight S (vert D i).h where
  obj X a := by rw [S.post_obj]; rfl
  map {X Y a b} f u := by
    refine Aligned.trans ?_ ((S.post_actMap K f u).vertex i).symm
    refine Aligned.trans ?_ (.of_eq (atV_comp ..).symm)
    exact (Aligned.of_eq (atV_postMap ..).symm).comp (.of_eq (atV_preMap ..).symm)
  assoc X a b :=
    (((S.post_assoc_atV ..).vertex i).trans (.of_eq (atV_preMap ..))).symm
  unit X :=
    (((S.post_unit_atV ..).vertex i).trans (.of_eq (atV_preMap ..))).symm

lemma pulledPre {F G : Enh D D} (f : F ⟶ G) {L : Shape} (r : L.Hom K) (X : Diag K D) :
    Aligned (preMap ((r.pull D).obj X) f) ((r.pull D).h.map (preMap X f)) :=
  (preMap_aligned ..).trans <| (Aligned.strict (DGCat.Obj.pull_pre ..) f).trans <|
    (Aligned.comp_strict ..).trans ((preMap_aligned ..).map _).symm

attribute [local irreducible] DGCat.Obj.post DGCat.Obj.comp preMap postMap

lemma tight_pull {L : Shape} (r : L.Hom K) :
    (S.post K).Tight (S.post L) (r.pull D).h where
  obj X a := by
    rw [S.post_ob, S.post_ob]
    exact (DGCat.Obj.pull_comp r ..).symm
  map f u := by
    refine (S.post_actMap ..).trans ?_
    refine (((postMap_preMap ..).symm).comp (pulledPre ..)).trans ?_
    refine Aligned.trans ?_ ((S.post_actMap ..).map _).symm
    exact .of_eq (Functor.map_comp ..).symm
  assoc X a b := (S.post_assoc_atV ..).trans <| (pulledPre ..).trans <|
    ((S.post_assoc_atV ..).map _).symm
  unit X := (S.post_unit_atV ..).trans <| (pulledPre ..).trans <|
    ((S.post_unit_atV ..).map _).symm

end Play
end OAI.NumberTheory.Langlands.DG

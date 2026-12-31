module

public import OAI.NumberTheory.Langlands.DG.PostWhisk
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.Move

/-!
# Coefficient actions by enhanced endofunctors, for calibration

We need associativity isomorphisms natural in both arguments. We do
*not* ask for pentagon or triangle in the definition, nor any higher
coherences (though certain applications need pentagon and triangle
on the underlying homotopy category).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
open _root_.CategoryTheory
open scoped Ac

structure Play (D : DGCat.{0}) (A : Ac.{0}) [Tensor A] where
  obj : A → Enh D D
  map {a b} : Mor a b → (obj a ⟶ obj b)
  id (a) : map (aid a) = 𝟙 (obj a)
  comp {a b c} (f : Mor a b) (g : Mor b c) : map (f ≫ₐ g) = map f ≫ map g
  add {a b} (f g : Mor a b) : map (f + g) = map f + map g
  assoc (a b) : (obj b).comp (obj a) ≅ obj (a ⊗ₒ b)
  natural {a a' b b'} (u : Mor a a') (v : Mor b b') :
    postMap (obj b) (map u) ≫
        preMap (obj a') (map v) ≫ (assoc a' b').hom =
      (assoc a b).hom ≫ map (u ⊗ₐ v)
  unit : obj (tUnit A) ≅ D.eta

variable {D E : DGCat.{0}} {A : Ac.{0}} [Tensor A]

/-- A DG h-functor as an AF. -/
def acFunctor [Stable D] [Stable E] (F : D.Obj ⥤ E.Obj) [F.Additive] :
    AF D.triCat.ac E.triCat.ac :=
  @TriCat.af D.triCat E.triCat F (inferInstanceAs F.Additive)

/-- Convert from DG h-isomorphism. -/
def acIso [Stable D] {X Y : D.triCat.ac} (e : (show D.Obj from X) ≅ (show D.Obj from Y)) :
    IsoA X Y :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

namespace Play

variable (S : Play D A)

/-- Object and morphism action on the homotopy category. -/
def act (X : D.Obj) (a : A) := (S.obj a).ob X

def actMap {X Y : D.Obj} {a b : A} (f : X ⟶ Y) (u : Mor a b) :
    (S.obj a).ob X ⟶ (S.obj b).ob Y :=
  (S.obj a).h.map f ≫ atV (S.map u) Y

lemma actMap_aid {X Y : D.Obj} (f : X ⟶ Y) (a : A) :
    S.actMap f (aid a) = (S.obj a).h.map f := by
  rw [actMap, S.id, atV_id]
  exact Category.comp_id _

lemma actMap_comp {X Y Z : D.Obj} {a b c : A} (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : Mor a b) (v : Mor b c) :
    S.actMap (f ≫ g) (u ≫ₐ v) = S.actMap f u ≫ S.actMap g v := by
  rw [actMap, S.comp, atV_comp, Functor.map_comp, Category.assoc,
    atV_nat_assoc, ← Category.assoc]
  rfl

lemma assoc_actMap {X Y : D.Obj} (f : X ⟶ Y) {a a' b b'} (u : Mor a a') (v : Mor b b') :
    S.actMap (S.actMap f u) v ≫ atV (S.assoc a' b').hom Y =
      atV (S.assoc a b).hom X ≫ S.actMap f (u ⊗ₐ v) := by
  have n := congrArg (atV · Y) (S.natural u v)
  rw [atV_comp, atV_comp, atV_comp, atV_postMap, atV_preMap] at n
  rw [actMap, actMap, Functor.map_comp, Category.assoc, Category.assoc, n,
    ← DGCat.Obj.comp_h_map, atV_nat_assoc]
  rfl

lemma unit_actMap {X Y : D.Obj} (f : X ⟶ Y) :
    S.actMap f (aid _) ≫ atV S.unit.hom Y =
      atV S.unit.hom X ≫ f := by
  rw [actMap_aid, atV_nat, D.eta_h_map]

lemma actMap_add_left {X Y : D.Obj} {a b} (f g : X ⟶ Y) (u : Mor a b) :
    S.actMap (f + g) u = S.actMap f u + S.actMap g u := by
  rw [actMap, Functor.map_add, Preadditive.add_comp]
  rfl

/-- Underlying module action. -/
def action [Stable D] : ActionA D.triCat.ac A where
  obj X a := S.act X a
  map {X Y} _ _ f u := @actMap _ _ _ S X Y _ _ f u
  map_aid X a := (S.actMap_aid (𝟙 (show D.Obj from X)) a).trans ((S.obj a).h.map_id _)
  map_seq := fun {X Y Z _ _ _} => @actMap_comp _ _ _ S X Y Z _ _ _
  add_map := fun {X Y _ _} => @actMap_add_left _ _ _ S X Y _ _
  map_add := by
    intro X Y a b f u v
    change @actMap _ _ _ S X Y _ _ f (u + v) = S.actMap f u + S.actMap f v
    erw [actMap, S.add, atV_add, Preadditive.comp_add]
    rfl
  assoc X a b := acIso (isoV (S.assoc a b) X)
  assoc_nat := fun {X Y _ _ _ _} f => @assoc_actMap _ _ _ S X Y f _ _ _ _
  unit X := acIso (isoV S.unit X)
  unit_nat := fun {X Y} => @unit_actMap _ _ _ S X Y

end Play

def Aligned.changeIso {C : Type*} [Category C] {x y X Y : C}
    (f : x ⟶ y) [IsIso f] (e : x = X) (d : y = Y) : X ≅ Y :=
  e ▸ d ▸ asIso f

lemma changeIso_aligned {C : Type*} [Category C] {x y X Y : C}
    (f : x ⟶ y) [IsIso f] (e : x = X) (d : y = Y) :
    Aligned (Aligned.changeIso f e d).hom f := by subst X Y; exact .refl

namespace Play

variable (S : Play D A) (K : Shape)

lemma aligned_atV_post2 {F G : Enh D E} (f : F ⟶ G) (x : Diag K D) :
    Aligned (atV (post2 K f) x) (preMap x f) := .of_eq (atV_post2 ..)

attribute [local irreducible] DGCat.Obj.post DGCat.Obj.comp preMap postMap post2


def postAssoc (a b) :
    ((S.obj b).post K).comp ((S.obj a).post K) ≅ (S.obj (a ⊗ₒ b)).post K :=
  Aligned.changeIso (post2 K (S.assoc a b).hom) (DGCat.Obj.comp_post ..) rfl

/-- Induced action on diagrams. -/
def post : Play (K ⤇ D) A where
  obj a := (S.obj a).post K
  map u := post2 K (S.map u)
  id a := by rw [S.id, post2_id]
  comp u v := by rw [S.comp, post2_comp]
  add u v := by rw [S.add, post2_add]
  assoc := S.postAssoc K
  natural u v := by
    unfold postAssoc
    apply Aligned.eq
    refine ((post2_postMap ..).symm.comp ((post2_preMap ..).symm.comp
      (changeIso_aligned ..))).trans ?_
    refine Aligned.trans ?_ ((changeIso_aligned ..).comp .refl).symm
    rw [← post2_comp, ← post2_comp, S.natural, post2_comp]
    exact .refl
  unit := Aligned.changeIso (post2 K S.unit.hom) rfl (DGCat.Obj.eta_post ..)

lemma post_map_atV {a b} (u : Mor a b) (x : Diag K D) :
    Aligned (atV ((S.post K).map u) x) (preMap x (S.map u)) := by
  have aligned : Aligned ((S.post K).map u) (post2 K (S.map u)) := by
    unfold post
    exact .refl
  refine (aligned.vertex _).trans ?_
  exact aligned_atV_post2 ..

lemma post_assoc_atV (a b) (x : Diag K D) :
    Aligned (atV ((S.post K).assoc a b).hom x) (preMap x (S.assoc a b).hom) :=
  ((changeIso_aligned ..).vertex _).trans (aligned_atV_post2 ..)

lemma post_unit_atV (x : Diag K D) :
    Aligned (atV (S.post K).unit.hom x) (preMap x S.unit.hom) :=
  ((changeIso_aligned ..).vertex _).trans (aligned_atV_post2 ..)

lemma post_obj (a : A) : (S.post K).obj a = (S.obj a).post K := rfl

lemma post_ob (a : A) (x : Diag K D) :
    ((S.post K).obj a).ob x = (S.obj a).comp x := by
  rw [post_obj]
  exact DGCat.Obj.post_ob ..

lemma post_actMap {a b} {x y : Diag K D} (f : x ⟶ y) (u : Mor a b) :
    Aligned ((S.post K).actMap f u)
      (postMap (S.obj a) f ≫ preMap y (S.map u)) :=
  ((Aligned.enh (S.post_obj K a) f).trans (postMap_aligned ..).symm).comp (S.post_map_atV ..)

end Play
end OAI.NumberTheory.Langlands.DG

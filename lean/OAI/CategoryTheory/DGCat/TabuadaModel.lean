import OAI.CategoryTheory.DGCat.FixedObjectModel
import OAI.CategoryTheory.DGCat.TabuadaFibration

/-!
Change of object sets and path objects yield the Tabuada model structure on small differential
graded categories.
-/

namespace OAI.CategoryTheory.DGCat.Tabuada

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits
noncomputable section

open DGCat FixedObjects FixedObjects.Generators FixedObjects.Ideal.DGIdeal
variable {ι σ τ : Type} {A B : FixedObjects ι} {C D : FixedObjects σ}

@[implicit_reducible] def reindex (C : FixedObjects ι) (u : σ→ι) : FixedObjects σ :=
  restrictObjects C.toDGCategory u
attribute [local implicit_reducible] Hom.toDGFunctor
@[implicit_reducible] def reindexMap (u : ι→σ) (f : C⟶D) : reindex C u ⟶ reindex D u where
 homMap _a _b := Hom.homMap f _ _
 map_comp {a b c} x y := Hom.map_comp f (a := u a) (b := u b) (c := u c) x y
 map_unit i := Hom.map_unit f (u i)

@[implicit_reducible] def toFunctor (u : ι→σ) (f : A⟶ reindex C u) :
    A.toDGCategory ⟶ C.toDGCategory :=
  Hom.toDGFunctor f≫ restrictionMap C.toDGCategory u

def ofFunctor (u : ι→σ) (f : A.toDGCategory⟶C.toDGCategory) (e : ∀ i, DGFunctor.obj f i = u i) :
    A⟶ reindex C u :=
  restrictMap f id u e

lemma toFunctor_ofFunctor (u : ι→σ) (f : A.toDGCategory⟶C.toDGCategory)
    (e : ∀i, DGFunctor.obj f i = u i) :
    toFunctor u (ofFunctor u f e) = f :=
  (functor_ext e (fun _ _ _x => (homCast_heq _ _ _).symm)).symm

lemma injective_toFunctor (u : ι→σ) {f g : A⟶ reindex C u} (e : toFunctor u f = toFunctor u g) :
    f = g :=
  Hom.ext fun _a _b x => eq_of_heq (chains.map_heq e x)

namespace Pushforward
variable (A) (u : ι→σ)

inductive Generator (i : Degree) : σ→σ→Type
| ofHom (a b:ι) (x : (A.homComplex a b).G i) : Generator i (u a) (u b)
@[implicit_reducible] def generators : Generators σ where
 elements := fun a b i => Generator A u i a b
 cycles := fun _ _ _ => Empty

private def generatorMap :
    Assignment (allElements A) (reindex (generators A u).freeCategory u) where
 element a b _i r := ⟨generator (.element (.ofHom a b r)), generator_degree (Arrow.element _)⟩
 cycle _a _b _i r := nomatch r

abbrev freeMap := (generatorMap A u).lift

inductive Relation : (a b : σ)→ ((generators A u).freeCategory.homComplex a b)→ Prop
| ofEq (a b:ι) (x y) (h:Hom.homMap (evaluation A) a b x= Hom.homMap (evaluation A) a b y) : Relation (u a) (u b) (Hom.homMap (freeMap A u) a b x- Hom.homMap (freeMap A u) a b y)
@[implicit_reducible] def relationIdeal : Ideal.DGIdeal (generators A u).freeCategory :=
  span (Relation A u)

private lemma quotient_respects {a b x y} (e:Hom.homMap (evaluation A) a b x=Hom.homMap (evaluation A) a b y) : Hom.homMap (freeMap A u ≫ reindexMap u (relationIdeal A u).projection) a b x=Hom.homMap (freeMap A u≫reindexMap u (relationIdeal A u).projection) a b y:= sub_eq_zero.mp <| (CochainMap.map_sub (Hom.homMap (relationIdeal A u).projection (u a) (u b)) ..).symm.trans <| projection_generator (Relation A u) _ _ _ (.ofEq _ _ x y e)

@[implicit_reducible] def push : FixedObjects σ := (relationIdeal A u).quotient

private lemma exists_unitMap :
    ∃ f : A⟶ reindex (push A u) u, evaluation A≫f = freeMap A u≫reindexMap u
      (relationIdeal A u).projection :=
  Hom.exists_factor (evaluation A) (surjective_evaluation A) _
    (fun _ _ _ _ => quotient_respects A u)

@[implicit_reducible] def fixedUnit : A⟶ reindex (push A u) u := (exists_unitMap A u).choose

lemma fixedUnit_eq :
    evaluation A≫ fixedUnit A u = freeMap A u≫reindexMap u (relationIdeal A u).projection :=
  (exists_unitMap A u).choose_spec

lemma fixed_ext {f g : push A u ⟶C} (h : fixedUnit A u≫reindexMap u f =
      fixedUnit A u≫reindexMap u g) :
    f = g := by
 apply (cancel_epi (relationIdeal A u).projection).1
 have l : freeMap A u≫ reindexMap u (relationIdeal A u).projection≫reindexMap u f=freeMap A u≫reindexMap u (relationIdeal A u).projection≫reindexMap u g:= by rw [←Category.assoc,←fixedUnit_eq,Category.assoc,h,←Category.assoc, fixedUnit_eq,Category.assoc]
 apply hom_ext
 · intro a b i x; cases x with | ofHom a b x=>
   let y := generator (Arrow.element (G := allElements A) x)
   have r :
       generator (Arrow.element (G := generators A u) (.ofHom a b x)) =
         Hom.homMap (freeMap A u) a b y :=
     (Assignment.lift_apply (generatorMap A u) (Arrow.element (G := allElements A) x)).symm
   rw [r]; exact Hom.congr_apply l a b y
 intro _ _ _ x; exact Empty.elim x

variable (f : A ⟶ reindex C u)

private def generatorValues : Assignment (generators A u) C where
 element _ _ _i
  | .ofHom a b x=> ⟨Hom.homMap f a b x.val,(Hom.homMap f a b).preservesDegree x.property⟩
 cycle _ _ _ r := nomatch r

private lemma freeMap_eval :
    freeMap A u≫ reindexMap u (generatorValues A u f).lift = evaluation A≫f := by
 apply hom_ext
 · intro a b i x
   rw [FixedObjects.comp_apply, FixedObjects.comp_apply]; rw [evaluation_apply]
   rw [show Hom.homMap (freeMap A u) a b (generator (.element x)) =
       generator  (Arrow.element (G := generators A u) (.ofHom a b x)) from Assignment.lift_apply
       (generatorMap A u) (Arrow.element x)]
   change Hom.homMap (generatorValues A u f).lift _ _
     (generator (Arrow.element (G := generators A u) (.ofHom a b x))) = _
   rw [Assignment.lift_apply]; rfl
 intro _ _ _ x; exact Empty.elim x

private lemma kills_relations : VanishesOn (relationIdeal A u) (generatorValues A u f).lift := by
 apply vanishesOn_span
 intro a b x h
 cases h with
 | ofEq a b x y h=> exact (CochainMap.map_sub (Hom.homMap (generatorValues A u f).lift (u a) (u b)) ..).trans <| sub_eq_zero.mpr <| (Hom.congr_apply (freeMap_eval A u f) a b x).trans <| (congrArg (Hom.homMap f a b) h).trans (Hom.congr_apply (freeMap_eval A u f) a b y).symm

@[implicit_reducible] def fixedDesc : push A u⟶ C :=
  (relationIdeal A u).desc (generatorValues A u f).lift (kills_relations A u f)

lemma fixedUnit_desc : fixedUnit A u≫ reindexMap u (fixedDesc A u f) = f := by
 apply (cancel_epi (evaluation A)).1
 rw [←Category.assoc, fixedUnit_eq, Category.assoc, show reindexMap u
     (relationIdeal A u).projection≫ reindexMap u (fixedDesc A u f) = reindexMap u
     (generatorValues A u f).lift from Hom.ext (fun _ _ _ => by rfl), freeMap_eval]

end Pushforward

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits
noncomputable section

open DGCat FixedObjects
variable {ι σ τ : Type} {A : FixedObjects ι} {B : FixedObjects σ} {C : FixedObjects τ}

def compReindexed (u : ι→σ) (v : σ→τ) (f : A⟶reindex B u) (g : B⟶reindex C v) : A⟶reindex C (v∘u) :=
  f≫ reindexMap u g

lemma toFunctor_compReindexed (u : ι→σ) (v : σ→τ) (f : A⟶reindex B u) (g : B⟶ reindex C v) :
    toFunctor u f≫toFunctor v g = toFunctor (v∘u) (compReindexed u v f g) :=
  functor_ext (fun _ => rfl) (fun _ _ _ => by rfl)

lemma toFunctor_precomp {L M : FixedObjects σ} {D : FixedObjects ι} (u : σ→ι) (g : L⟶M)
    (q : M⟶reindex D u) :
    Hom.toDGFunctor g≫ toFunctor u q = toFunctor u (g≫q) :=
  functor_ext (fun _ => rfl) (fun _ _ _ => by rfl)

lemma map_injective (A : FixedObjects σ) (f g : B⟶A) (p : Hom.toDGFunctor f = Hom.toDGFunctor g) :
    f = g :=
  Hom.ext fun _i _j x => eq_of_heq (chains.map_heq p x)

lemma map_id (A : FixedObjects ι) : Hom.toDGFunctor (A := A) (B := A) (𝟙 A)=𝟙 A.toDGCategory :=
  functor_ext (fun _ => rfl) (fun _ _ _ => by rfl)

lemma map_comp {X Y Z : FixedObjects ι} (f : X⟶Y) (g : Y⟶Z) :
    Hom.toDGFunctor (A := X) (B := Z) (f≫g) =
      (show X.toDGCategory⟶Y.toDGCategory from Hom.toDGFunctor f)≫Hom.toDGFunctor (A := Y)
      (B := Z) g :=
  functor_ext (fun _ => rfl) (fun _ _ _ => by rfl)

namespace Pushforward
variable (A) (u : ι→σ) (v : σ→τ)

abbrev unitMap : A.toDGCategory⟶(push A u).toDGCategory := toFunctor u (fixedUnit A u)

variable (f : A.toDGCategory ⟶ C.toDGCategory) (p : ∀ i, DGFunctor.obj f i = v (u i))

def desc : push A u ⟶ reindex C v := fixedDesc A u (C := reindex C v) (ofFunctor (v∘u) f p)

set_option backward.isDefEq.respectTransparency false in
lemma unit_desc : unitMap A u≫ toFunctor v (desc A u v f p) = f := by
 rw [show unitMap A u = toFunctor u (fixedUnit A u) from rfl, toFunctor_compReindexed]
 change toFunctor (v∘u) (fixedUnit A u≫ reindexMap u (desc ..)) = f
 rw [show fixedUnit A u≫ reindexMap u (desc A u v f p) = ofFunctor (v∘u) f p from fixedUnit_desc ..]; exact toFunctor_ofFunctor _ f p

lemma desc_unique (y z : push A u⟶ reindex C v) (e: unitMap A u ≫toFunctor v y=unitMap A u≫toFunctor v z): y=z := fixed_ext A u <| injective_toFunctor (v∘u) ((toFunctor_compReindexed u v (fixedUnit A u) y).symm.trans <| e.trans <| toFunctor_compReindexed u v (fixedUnit A u) z)

lemma functor_ext {y z : (push A u).toDGCategory⟶C.toDGCategory} (t : ∀i, DGFunctor.obj y i =
      DGFunctor.obj z i) (p : unitMap A u≫y = unitMap A u≫z) :
    y = z := by
 let v := DGFunctor.obj z
 let α := ofFunctor v y t; let β := ofFunctor v z (fun _ => rfl)
 calc
 y = toFunctor v α := (toFunctor_ofFunctor v y t).symm
 _=toFunctor v β:= congrArg (toFunctor v) (desc_unique A u v α β <| by erw [toFunctor_ofFunctor,toFunctor_ofFunctor]; exact p)
 _ = z := toFunctor_ofFunctor ..

end Pushforward

variable {J : Type} [SmallCategory J] (F : J⥤ DGCategory)
namespace Colimit
/-- Projection to the set of objects. -/
def objects : DGCategory ⥤ Type where
 obj A := A.Obj
 map f := TypeCat.ofHom (DGFunctor.obj f)
 map_id _ := rfl
 map_comp _ _ := rfl

abbrev objectDiagram := F⋙objects

abbrev objectColimit := colimit (objectDiagram F)

def objInclusion (i : J) : (F.obj i).Obj → objectColimit F := colimit.ι (objectDiagram F) i

lemma objInclusion_natural {i j : J} (f : i⟶j) x :
    objInclusion F j (DGFunctor.obj (F.map f) x) = objInclusion F i x :=
  ConcreteCategory.congr_hom (colimit.w (objectDiagram F) f) x

open Pushforward

@[implicit_reducible] def pushforward (j : J) : FixedObjects (objectColimit F) :=
  push (ofDGCategory (F.obj j)) (objInclusion F j)

abbrev unitMap (j : J) : F.obj j⟶ (pushforward F j).toDGCategory :=
  Pushforward.unitMap (ofDGCategory (F.obj j)) (objInclusion F j)

@[implicit_reducible] def transition {i j : J} (f : i⟶j) : pushforward F i ⟶ pushforward F j :=
  Pushforward.desc (ofDGCategory (F.obj i)) (objInclusion F i) id (C := pushforward F j)
    (F.map f≫Colimit.unitMap F j) (objInclusion_natural F f)

lemma unitMap_natural {i j : J} (f : i⟶j) :
    Colimit.unitMap F i≫ Hom.toDGFunctor (transition F f) = F.map f≫ Colimit.unitMap F j :=
  Eq.trans (Tabuada.functor_ext (fun _ => rfl) (fun _ _ _ => by rfl) :
      Colimit.unitMap F i≫Hom.toDGFunctor (transition F f) = Colimit.unitMap F i≫toFunctor
      (C := pushforward F j) id (transition F f)) (unit_desc (ofDGCategory (F.obj i))
      (objInclusion F i) id (C := pushforward F j) (F.map f≫ Colimit.unitMap F j) _)

set_option backward.isDefEq.respectTransparency false in
lemma transition_id (j : J) : transition F (𝟙 j)=𝟙 _ := by
 refine map_injective _ _ _ <| Pushforward.functor_ext (ofDGCategory (F.obj j)) (objInclusion F j) (C:=pushforward F j) (fun _=>rfl) ?_
 rw [unitMap_natural, F.map_id, Category.id_comp, map_id]
 exact (Category.comp_id (Colimit.unitMap F j)).symm

set_option backward.isDefEq.respectTransparency false in
lemma transition_comp {i j k : J} (f : i⟶j) (g : j⟶k) :
    transition F (f≫g) = transition F f≫transition F g := by
 apply map_injective _ _ _
 refine Pushforward.functor_ext (ofDGCategory (F.obj i)) (objInclusion F i) (C := pushforward F k)
   (fun _ => rfl) ?_
 rw [unitMap_natural, F.map_comp, map_comp]
 change _ = Colimit.unitMap F i≫ Hom.toDGFunctor (transition F f)≫ Hom.toDGFunctor (transition F g)
 rw [←Category.assoc (Colimit.unitMap F i), unitMap_natural, Category.assoc (F.map f)
     (Colimit.unitMap F j), unitMap_natural, Category.assoc]

@[implicit_reducible] def fixedDiagram : J ⥤ FixedObjects (objectColimit F) where
 obj := pushforward F
 map := transition F
 map_id := transition_id F
 map_comp := transition_comp F

abbrev fixedCocone := FixedObjects.Colimit.cocone (fixedDiagram F)

abbrev obj := (fixedCocone F).pt.toDGCategory

def inclusion (j : J) : F.obj j ⟶ obj F :=
  Colimit.unitMap F j≫ Hom.toDGFunctor ((fixedCocone F).ι.app j)

attribute [local implicit_reducible] FixedObjects.Colimit.cocone
set_option backward.isDefEq.respectTransparency false in
def cocone : Cocone F where
 pt := obj F
 ι :=
    { app := inclusion F
      naturality := by
        intro i j f; change F.map f≫ (Colimit.unitMap F j≫ Hom.toDGFunctor ((fixedCocone F).ι.app j)) = (Colimit.unitMap F i ≫ Hom.toDGFunctor ((fixedCocone F).ι.app i))≫𝟙 _
        have W := (fixedCocone F).w f
        change transition F f≫_ = _ at W
        rw [←Category.assoc, ←unitMap_natural, Category.assoc]
        calc
         _ = Colimit.unitMap F i≫ Hom.toDGFunctor (transition F f≫((fixedCocone F).ι.app j)) := ?_
         _=_ := by rw [W,Category.comp_id]

        rw [map_comp] }

variable (c : Cocone F)

@[implicit_reducible] def descObj : objectColimit F → c.pt.Obj :=
  colimit.desc (objectDiagram F) (objects.mapCocone c)

lemma descObj_inclusion j x : descObj F c (objInclusion F j x) = DGFunctor.obj (c.ι.app j) x :=
  ConcreteCategory.congr_hom (colimit.ι_desc (objects.mapCocone c) j) x

@[implicit_reducible] def fixedLeg (j : J) :
    pushforward F j⟶ reindex (ofDGCategory c.pt) (descObj F c) :=
  Pushforward.desc (ofDGCategory (F.obj j)) (objInclusion F j) (descObj F c)
    (C := ofDGCategory c.pt) (c.ι.app j) (fun i => (descObj_inclusion F c j i).symm)

lemma unitMap_fixedLeg (j) :
    Colimit.unitMap F j≫ toFunctor (descObj F c) (fixedLeg F c j) = c.ι.app j := unit_desc ..

lemma fixedLeg_natural (i j : J) (f : i⟶j) : transition F f≫fixedLeg F c j = fixedLeg F c i := by
 apply Pushforward.desc_unique (ofDGCategory (F.obj i)) (objInclusion F i) (descObj F c)
 change Colimit.unitMap F i≫toFunctor (descObj F c) (transition F f≫fixedLeg F c j) =
   Colimit.unitMap F i≫toFunctor (descObj F c) (fixedLeg F c i)
 rw [← toFunctor_precomp, ←Category.assoc, unitMap_natural, Category.assoc, unitMap_fixedLeg, c.w]; exact (unitMap_fixedLeg F c i).symm

@[implicit_reducible] def fixedCoconeOf : Cocone (fixedDiagram F) where
 pt := reindex (ofDGCategory c.pt) (descObj F c)
 ι :=
    { app := fixedLeg F c
      naturality := fun i j f => Eq.trans (fixedLeg_natural F c i j f) (Category.comp_id (fixedLeg F c i)).symm }

abbrev desc : obj F⟶ c.pt :=
  toFunctor (descObj F c) ((FixedObjects.Colimit.isColimit (fixedDiagram F)).desc
      (fixedCoconeOf F c))

lemma fixedInclusion_desc (j : J) :
    Hom.toDGFunctor ((fixedCocone F).ι.app j)≫ Tabuada.Colimit.desc F c = toFunctor (descObj F c)
      (fixedLeg F c j) := by
 change Hom.toDGFunctor ((fixedCocone F).ι.app j)≫toFunctor (descObj F c)
   ((FixedObjects.Colimit.isColimit (fixedDiagram F)).desc (fixedCoconeOf F c)) = _
 refine (toFunctor_precomp (descObj F c) _ _).trans (congrArg _ ?_)
 exact (FixedObjects.Colimit.isColimit (fixedDiagram F)).fac (fixedCoconeOf F c) j

set_option backward.isDefEq.respectTransparency false in
lemma inclusion_desc (j : J) : inclusion F j≫ Tabuada.Colimit.desc F c = c.ι.app j := by
  rw [inclusion, Category.assoc, fixedInclusion_desc]; exact unitMap_fixedLeg ..

set_option backward.isDefEq.respectTransparency false in
lemma desc_unique (f : obj F⟶c.pt) (k : ∀ j, inclusion F j≫f = c.ι.app j) :
    f = Tabuada.Colimit.desc F c := by
 have H (x : objectColimit F) : DGFunctor.obj f x = descObj F c x := by
   obtain ⟨j, u, rfl⟩ := Types.jointly_surjective' (F := objectDiagram F) x
   exact (obj_eq (k j) u).trans (descObj_inclusion F c j u).symm
 let y := ofFunctor (C := ofDGCategory c.pt) (A := (fixedCocone F).pt) (descObj F c) f H
 have Had : toFunctor (descObj F c) y = f := toFunctor_ofFunctor (C := ofDGCategory c.pt) _ f H
 have M i : (fixedCocone F).ι.app i≫ y = fixedLeg F c i :=
   Pushforward.desc_unique (ofDGCategory (F.obj i)) (objInclusion F i) (descObj F c) _ _ (by
    rw [unitMap_fixedLeg F c i, ←toFunctor_precomp, Had, ← Category.assoc]
    exact k i)
 rw [←Had, show y = (FixedObjects.Colimit.isColimit (fixedDiagram F)).desc
     (fixedCoconeOf F c) from (FixedObjects.Colimit.isColimit ..).uniq (fixedCoconeOf F c) y M]

def isColimit : IsColimit (cocone F) where
 desc := Tabuada.Colimit.desc F
 fac := inclusion_desc F
 uniq := Tabuada.Colimit.desc_unique F

end Colimit

instance hasColimits : HasColimits DGCategory := { has_colimits_of_shape := fun _ _ => { has_colimit := fun F => ⟨⟨⟨_, Tabuada.Colimit.isColimit F⟩⟩⟩ } }

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits MorphismProperty
noncomputable section

open DGCat FixedObjects Pushforward
variable {ι σ : Type} {A B C D X Y : DGCategory}

abbrev cofibrations : MorphismProperty DGCategory := trivialFibrations.llp

set_option maxHeartbeats 250000 in
lemma hasLift_of_obj_lift {A : FixedObjects ι} {X Y : DGCategory} (p : X⟶Y) (u : ι→σ)
 (f : A.toDGCategory⟶ X)(g : (push A u).toDGCategory⟶Y)
 (s : CommSq f (unitMap A u) p g) (o : σ→X.Obj) (x : ∀ i, DGFunctor.obj f i = o (u i))(y : ∀ i,
     DGFunctor.obj p (o i) = DGFunctor.obj g i) : s.HasLift := by
 let L := desc A u o (C := ofDGCategory X) f x
 let l := toFunctor (C := ofDGCategory X) o L
 have h : unitMap A u≫l = f := unit_desc A u o (C := ofDGCategory X) f x
 refine CommSq.HasLift.mk' ⟨l, h, Pushforward.functor_ext A u (C := ofDGCategory Y) (y := l≫p)
     (z := g) y ?_⟩
 exact (Category.assoc _ l p).symm.trans <| Eq.trans (congrArg (· ≫ p) h) s.w

lemma cofibration_add_objects (A : FixedObjects ι) (B : Type) :
    Tabuada.cofibrations (unitMap A (Sum.inl : ι→ι⊕B)) := by
 intro X Y p q
 constructor
 intro f g s
 let z := surjInv ((trivialFibration_iff.mp q).1)
 let o : ι⊕B→X.Obj := Sum.elim (DGFunctor.obj f) (fun b => z (DGFunctor.obj g (.inr b)))
 refine hasLift_of_obj_lift p Sum.inl f g s o (fun _ => rfl) ?_
 intro r; cases r with
 | inl a=>exact obj_eq s.w a
 | inr b=>exact surjInv_eq _ _

attribute [local implicit_reducible] Hom.toDGFunctor DGFunctor.comp
lemma quasi_homCast {x y u v : A.Obj} (p : x = y) (q : u = v) :
    CochainMap.QuasiIso (homCast p q) := by
  subst x u; exact CochainMap.quasiIso_id _

lemma cofibration_of_fixed {A B : FixedObjects ι} {f : A⟶B} (p : FixedObjects.cofibrations ι f) :
    Tabuada.cofibrations (show A.toDGCategory⟶B.toDGCategory from Hom.toDGFunctor f) := by
 intro X Y q e
 constructor
 intro g h t
 let a := DGFunctor.obj g; let b := DGFunctor.obj h
 let P := restrictMap q a b (fun i => obj_eq t.w i)
 let x := ofFunctor (C := ofDGCategory X) a g (fun _ => rfl); let y := ofFunctor (C := ofDGCategory Y) b h (fun _ => rfl)
 have R :
     ∀ (K : FixedObjects ι) (ρ : K⟶ restrictObjects X a), toFunctor a (C := ofDGCategory X) ρ≫ q =
       toFunctor b (C := ofDGCategory Y) (ρ≫P) := by
   intro K R; refine Tabuada.functor_ext (fun i => obj_eq t.w i) (fun i j r => ?_); exact (homCast_heq (obj_eq t.w i) (obj_eq t.w j) _).symm
 have U : toFunctor a (C := ofDGCategory X) x = g := toFunctor_ofFunctor a (C := ofDGCategory X) g _
 have V : toFunctor b (C := ofDGCategory Y) y = h := toFunctor_ofFunctor b (C := ofDGCategory Y) h _
 have T : CommSq x f P y := ⟨injective_toFunctor b (C:=ofDGCategory Y) (Eq.trans (R _ _).symm <| Eq.trans (congrArg (·≫q) U) <| Eq.trans t.w <| Eq.trans (congrArg ((Hom.toDGFunctor f: A.toDGCategory ⟶ B.toDGCategory)≫·) V.symm) (toFunctor_precomp b f y))⟩
 have H : HasLiftingProperty f P := p _ <| GeneratingCofibrations.trivialFibration_iff_boundaryLifting.2 fun i j=> by
    apply PathObject.AcyclicSurjection.boundaryLifting_iff _|>.2; have Q := PathObject.AcyclicSurjection.boundaryLifting_iff _|>.1 ((trivialFibration_iff.mp e).2 (a i) (a j))
    let v := (fun i => obj_eq t.w i)
    exact ⟨(surjective_homCast (v i) (v j)).comp Q.1, CochainMap.quasiIso_comp _ _ Q.2
        (quasi_homCast (A := Y) (v i) (v j))⟩
 refine CommSq.HasLift.mk' ⟨toFunctor (C := ofDGCategory X) a T.lift,
     ((toFunctor_precomp a f T.lift).trans ?_), (R B T.lift).trans ?_⟩
 · exact (congrArg (toFunctor (C := ofDGCategory X) a) T.fac_left).trans U
 exact (congrArg (toFunctor (C := ofDGCategory Y) b) T.fac_right).trans V

lemma trivialFibration_of_fixed (p : ι→ B.Obj) (W : Surjective p) {R : FixedObjects ι}
    {f : R⟶ restrictObjects B p} (q : GeneratingCofibrations.trivialFibrations ι f) :
    trivialFibrations (show R.toDGCategory⟶B from toFunctor p (C := ofDGCategory B) f) :=
  trivialFibration_iff.mpr ⟨W, GeneratingCofibrations.trivialFibration_iff_boundaryLifting.1 q⟩

lemma factor_cofibration_trivialFibration (F : X⟶Y) :
    Nonempty (MapFactorizationData Tabuada.cofibrations trivialFibrations F) := by
 let u := (Sum.inl : X.Obj → X.Obj ⊕ Y.Obj)
 let v := Sum.elim (DGFunctor.obj F) id
 let w := desc (ofDGCategory X) u v (C := ofDGCategory Y) F (fun _ => rfl)
 let S :=
   factorizationData (FixedObjects.cofibrations _) (GeneratingCofibrations.trivialFibrations _) w
 refine ⟨⟨S.Z.toDGCategory, unitMap (ofDGCategory X) u ≫ Hom.toDGFunctor S.i,
       (toFunctor (C := ofDGCategory Y) v S.p), Eq.trans (Category.assoc ..)
       (Eq.trans (congrArg (unitMap (ofDGCategory X) u ≫ ·) ?_) (unit_desc (ofDGCategory X) u v
         (C := ofDGCategory Y) F (fun _ => rfl))), Tabuada.cofibrations.comp_mem _ _
       (cofibration_add_objects (ofDGCategory X) Y.Obj) (cofibration_of_fixed S.hi),
       trivialFibration_of_fixed v (fun x => ⟨.inr x, rfl⟩) S.hp⟩⟩
 exact (toFunctor_precomp v S.i S.p).trans (congrArg (toFunctor (C := ofDGCategory Y) v) S.fac)

instance instHasFactorizationCofAcy : HasFactorization Tabuada.cofibrations trivialFibrations :=
  HasFactorization.mk factor_cofibration_trivialFibration

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory Limits MorphismProperty
  HomotopicalAlgebra
open PathObject
noncomputable section

variable {A B C X Y D : DGCategory} (f : A⟶B)

lemma weakEquiv_source : quasiEquivalences (show mappingPath f⟶A from source f) :=
  ⟨quasi_source f, fun a => ⟨constant f a, ⟨HomotopyEquiv.unit _ _⟩⟩⟩

lemma weakEquiv_inclusion : quasiEquivalences (show A⟶mappingPath f from inclusion f) :=
  quasiEquivalences.of_postcomp (weakEquiv_source f)
    (by rw [show (inclusion f : A⟶_) ≫ source f=𝟙 A from source_inclusion f]; exact quasiEquivalences.identity _)

attribute [local implicit_reducible] target
lemma fibration_target : fibrations (show mappingPath f⟶B from target f) := by
 refine ⟨fun a b => surjective_snd _ _, ?_⟩
 intro a b h; let g : HomotopyEquiv B (DGFunctor.obj f a.src) a.tgt := ⟨a.arrow, a.closed, (homotopyEquiv_iff_quasi_precomp a.closed).2 a.quasi_precomp⟩
 let i := g.comp h
 let z : PathObj f := ⟨a.src, b, i.val, i.closed, quasi_precomp i.closed i.invertible⟩
 let v : a.homComplex z := (A.unit a.src, h.val, 0)
 have w : ClosedZero (mappingPath f) v := by
   refine (mem_cycles ..).mpr ⟨ (HomotopyEquiv.unit ..).closed, h.closed, Submodule.zero_mem _, ?_⟩
   change (B.homComplex ..).d 0 = (B.comp ..).e i.val (DGFunctor.map f a.src a.src
       (A.unit _))-(B.comp ..).e h.val a.arrow
   rw [DGFunctor.map_unit, B.id_comp, map_zero]; exact (sub_self i.val).symm
 exact ⟨z, ⟨v, w, reflects_homotopyEquiv (source f) w (quasi_source f)
       (HomotopyEquiv.invertible_unit _)⟩, rfl, HomotopyEquiv.ext rfl⟩

abbrev trivialCofibrations : MorphismProperty DGCategory := cofibrations⊓quasiEquivalences

lemma factor_trivialCofibration_fibration (f : A⟶B) :
    Nonempty (MapFactorizationData trivialCofibrations fibrations f) := by
 let k := factorizationData cofibrations trivialFibrations (show A⟶mappingPath f from inclusion f)
 refine ⟨⟨k.Z, k.i, k.p≫target f, ?_ , ⟨k.hi, ?_⟩, fibrations.comp_mem _ _ (And.left k.hp)
       (fibration_target f)⟩⟩
 · rw [←Category.assoc, k.fac]; exact target_inclusion f
 apply quasiEquivalences.of_postcomp (And.right k.hp)
 rw [k.fac]; exact weakEquiv_inclusion f

open DGCat FixedObjects

abbrev terminalObj : DGCategory := (zeroCategory Unit).toDGCategory

instance : HasFiniteLimits DGCategory := by
 let : Subsingleton terminalObj.Obj := inferInstanceAs (Subsingleton Unit)
 let (x y : terminalObj.Obj) : Subsingleton (terminalObj.homComplex x y).V :=
   inferInstanceAs (Subsingleton ((zeroCategory Unit).homComplex x y).V)
 let φ (A : DGCategory) : A⟶terminalObj := {
   obj _ := ()
   map _ _ := 0
   map_comp := by intro a b c x y; apply Subsingleton.elim
   map_unit := fun _ => Subsingleton.elim .. }
 have (A : DGCategory) : Nonempty (A⟶terminalObj) := ⟨φ A⟩
 have (A : DGCategory) : Subsingleton (A⟶terminalObj) := ⟨fun x y => by
   refine functor_ext (B := terminalObj) (fun a => Subsingleton.elim (DGFunctor.obj x a) _) ?_
   intro a b q; apply heq_of_eq; exact Subsingleton.elim ..  ⟩
 have : HasTerminal DGCategory := hasTerminal_of_unique terminalObj
 exact hasFiniteLimits_of_hasTerminal_and_pullbacks

instance weakEquivStructure : CategoryWithWeakEquivalences DGCategory := ⟨quasiEquivalences⟩

instance fibrationStructure : CategoryWithFibrations DGCategory := ⟨fibrations⟩

instance cofibrationStructure : CategoryWithCofibrations DGCategory := ⟨Tabuada.cofibrations⟩

instance : HasFactorization trivialCofibrations fibrations :=
  .mk factor_trivialCofibration_fibration

instance : IsWeakFactorizationSystem (HomotopicalAlgebra.cofibrations DGCategory) (HomotopicalAlgebra.trivialFibrations DGCategory) := by
 change IsWeakFactorizationSystem Tabuada.cofibrations trivialFibrations
 exact IsWeakFactorizationSystem.mk' _ _ (fun _ _ i p => i _ p)

instance : (weakEquivalences DGCategory).HasTwoOutOfThreeProperty :=
  show quasiEquivalences.HasTwoOutOfThreeProperty from inferInstance

instance : IsWeakFactorizationSystem (HomotopicalAlgebra.trivialCofibrations DGCategory) (HomotopicalAlgebra.fibrations DGCategory) := by
 change IsWeakFactorizationSystem trivialCofibrations fibrations
 refine IsWeakFactorizationSystem.mk' _ _ ?_
 intro A B X Y i p h k
 have := (fibration_iff p).mpr k
 have := (mem_trivialCofibrations_iff i).mp h|>.1
 have := (mem_trivialCofibrations_iff i).mp h|>.2
 let H₁ : (HomotopicalAlgebra.trivialCofibrations DGCategory).HasFactorization (HomotopicalAlgebra.fibrations DGCategory) :=
   inferInstanceAs (HasFactorization trivialCofibrations fibrations)
 let H₂ : (HomotopicalAlgebra.fibrations DGCategory).IsStableUnderComposition :=
   inferInstanceAs fibrations.IsStableUnderComposition
 let H₃ : (HomotopicalAlgebra.fibrations DGCategory).IsStableUnderBaseChange :=
   inferInstanceAs fibrations.IsStableUnderBaseChange
 apply ModelCategory.hasLiftingProperty_of_joyalTrickDual (C := DGCategory)
 intro A B X Y i p _ _ _
 exact hasLiftingProperty_of_wfs (W₁ := HomotopicalAlgebra.cofibrations DGCategory)
   (W₂ := _root_.HomotopicalAlgebra.trivialFibrations DGCategory) i p (mem_cofibrations i)
   (mem_trivialFibrations p)

instance modelCategory : ModelCategory DGCategory := ModelCategory.mk' _

end

end OAI.CategoryTheory.DGCat.Tabuada

namespace OAI.CategoryTheory.DGCat.Tabuada

open OAI.Algebra.BigradedComplex BigradedDG Function _root_.CategoryTheory _root_.CategoryTheory.Limits
  MorphismProperty

noncomputable section
open DGCat FixedObjects
open BigradedDG.Cochain.GradedProduct
namespace Limits.Products
variable {J : Type} {X : J→Cochain} {A B : Cochain}

def pairLift (p : ∀ i, Pairing A B (X i)) : Pairing A B (Cochain.GradedProduct.product X) :=
  (BigradedDG.product A B).post (collect fun i => Tensor.lift (p i))

lemma eval_pairLift (p : ∀ i, Pairing A B (X i)) (i x y) :
    ev X ((pairLift p).e x y) i = (p i).e x y := by
  rw [pairLift, Pairing.e_post, collect_ev, Tensor.lift_prod]

variable (X : J→DGCategory)

abbrev Objects := (j : J)→ (X j).Obj

abbrev homFamily (a b : Objects X) (i : J) := (X i).homComplex (a i) (b i)

abbrev homComplex (a b : Objects X) := Cochain.GradedProduct.product (homFamily X a b)

def comp (a b c : Objects X) : Pairing (homComplex X b c) (homComplex X a b) (homComplex X a c) :=
  pairLift fun i => (((X i).comp (a i) (b i) (c i)).arg₁ (coord _ i)).arg₂ (coord _ i)

lemma eval_comp (a b c : Objects X) (x y i) :
    ev _ ((comp X a b c).e x y) i = ((X i).comp ..).e (ev _ x i) (ev _ y i) :=
  eval_pairLift ..

def unit (a : Objects X) : homComplex X a a :=
  tuple _ 0 (fun i => (X i).unit (a i)) (fun i => (X i).unit_deg)

lemma unit_closed (a : Objects X) : unit X a ∈ (homComplex X a a).cx.cycles 0 := by
 constructor; exact (mem_deg _).2 (fun i => (X i).unit_deg)
 exact Cochain.GradedProduct.ext _ (fun i => (X i).unit_closed (a i))

@[implicit_reducible] def fixedProduct : FixedObjects (Objects X) where
 homComplex := homComplex X
 comp := comp X
 unit := unit X
 unit_closed := unit_closed X
 unit_comp a b x := Cochain.GradedProduct.ext _ (fun i => (eval_comp X a b b (unit X b) x i).trans ((X i).comp_id (ev _ x i)))
 comp_unit a b x := Cochain.GradedProduct.ext _ (fun i => (eval_comp X a a b x (unit X a) i).trans ((X i).id_comp (ev _ x i)))
 assoc {a b c d} x y z:= by refine Cochain.GradedProduct.ext _ (fun i=>?_); simp only [eval_comp,(X i).assoc']

set_option backward.isDefEq.respectTransparency false
@[implicit_reducible] def proj (j : J) : (fixedProduct X).toDGCategory⟶ X j where
 obj a := a j
 map a b := coord (homFamily X a b) j
 map_comp := fun _x _y => eval_comp ..
 map_unit := fun _ => rfl

variable {X} {P : DGCategory} (F : ∀ i, P⟶ X i)
include F
def lift : P⟶(fixedProduct X).toDGCategory where
 obj p i := DGFunctor.obj (F i) p
 map a b := collect (X := homFamily X _ _) (fun i => DGFunctor.map (F i) a b)
 map_comp {a b c} x y := by
   refine Cochain.GradedProduct.ext (homFamily X _ _) (fun i => ?_)
   let v (a : P.Obj)(i : J) := DGFunctor.obj (F i) a
   let C (a b : P.Obj) : BigradedDG.Hom (P.homComplex a b) (homComplex X (v a) (v b)) :=
     collect (fun i => DGFunctor.map (F i) a b)
   exact ((F i).map_comp x y).trans (eval_comp X (v a) (v b) (v c) (C b c x) (C a b y) i).symm
 map_unit := fun a => Cochain.GradedProduct.ext _ (fun i => DGFunctor.map_unit (F i) a)

lemma lift_proj (i : J) : lift F≫proj X i = F i := functor_ext (fun _ => rfl) (fun _ _ _ => HEq.rfl)

omit F in
private lemma eval_cast_heq {a b c d : Objects X} (p : a = b) (q : c = d) (i : J) (x) :
    HEq (ev _ (homCast (A := (fixedProduct X).toDGCategory) p q x) i) (ev _ x i) := by
  subst a c; rfl

lemma lift_unique (u : P⟶(fixedProduct X).toDGCategory) (e : ∀ i, u ≫ proj X i = F i) :
    u = lift F := by
 let a (p : P.Obj) : DGFunctor.obj u p = DGFunctor.obj (lift F) p := funext fun i => obj_eq (e i) p
 refine functor_ext a ?_
 intro k l x
 refine HEq.trans (homCast_heq (A := (fixedProduct X).toDGCategory) (a k) (a l) _).symm
   (heq_of_eq ?_)
 apply Cochain.GradedProduct.ext _; intro i
 have t := chains.map_heq (e i) x
 change _ = DGFunctor.map (F i) k l x

 exact eq_of_heq ((eval_cast_heq (X := X) (a k) (a l) _ _ : HEq (ev _ _ i)
       (DGFunctor.map (u≫proj X i) k l x)).trans t)
omit F
variable (X)

def isLimit : IsLimit (Fan.mk (fixedProduct X).toDGCategory (proj X)) :=
  Fan.IsLimit.mk _ (fun s => lift s.proj) (fun _s _j => lift_proj ..)
    (fun _s m h => lift_unique _ m h)

instance : HasProducts.{0} DGCategory :=
  hasProducts_of_limit_fans (fun X => Fan.mk (fixedProduct X).toDGCategory (proj X)) isLimit

instance : HasLimits DGCategory := has_limits_of_hasEqualizers_and_products

end Limits.Products
end

end OAI.CategoryTheory.DGCat.Tabuada

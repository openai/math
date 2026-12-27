module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RepBy
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Center.Linear

/-!
# Linearity

When P is linear, this file supplies linearity on TestAb P and Obj P:
scalars act from P on every test since they act through the center.

**Usage**: `open scoped OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ObjLinear`. As usual with linear category
instances, beware specializing a generic scalar theorem to a ring with
preexisting action instances. Avoid this scoped extension for ℤ or in
the presence of competing instances such as linearity on Ab itself.
Absolutely fine over any field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2

universe v h

variable {R : Type*} [Ring R]
variable {P Q : Type*} [Category* P] [Category* Q] [Preadditive P] [Preadditive Q]
variable [Linear R P] [Linear R Q]

namespace ObjLinear


variable (P) in
def centerApp (c : CatCenter P) (X : P ⥤+ AddCommGrpCat.{v}) : X ⟶ X :=
  ⟨Functor.whiskerRight c X.obj⟩

def single (c : CatCenter P) : CatCenter (P ⥤+ AddCommGrpCat.{v}) where
  app := centerApp P c
  naturality _ _ f := by
    ext A : 3
    exact (f.hom.naturality (c.app A)).symm
variable (P) in
def center : CatCenter P →+* CatCenter (P ⥤+ AddCommGrpCat.{v}) where
  toFun := single
  map_one' := by
    ext X A : 4
    exact X.obj.map_id A
  map_mul' c d := by
    ext X A : 4
    exact X.obj.map_comp (d.app A) (c.app A)
  map_zero' := by
    ext X A : 4
    exact X.obj.map_zero _ _
  map_add' c d := by
    ext X A : 4
    exact X.obj.map_add

scoped instance (priority := low) : Linear R (P ⥤+ AddCommGrpCat.{v}) :=
  Linear.ofRingMorphism ((center P).comp (Linear.toCatCenter R P))

lemma smul_app {X Y : P ⥤+ AddCommGrpCat.{v}} (r : R) (f : X ⟶ Y) (p : P) :
    (r • f).hom.app p = X.obj.map (r • 𝟙 p) ≫ f.hom.app p := rfl

lemma smul_id_app (X : P ⥤+ AddCommGrpCat.{v}) (r : R) (p : P) :
    (r • 𝟙 X).hom.app p = X.obj.map (r • 𝟙 p) := Category.comp_id _

scoped instance : (reps P).Linear R := by
  rw [Functor.linear_iff]
  intro p r
  ext X : 3
  rw [smul_id_app]
  exact (smul_id_app X r p).symm

scoped instance (F : P ⥤ Q) [F.Additive] [F.Linear R] :
    (Additive.pre (C := AddCommGrpCat.{v}) F).Linear R := by
  rw [Functor.linear_iff]
  intro X r
  ext p : 3
  rw [smul_id_app]
  change (r • 𝟙 X).hom.app (F.obj p) = X.obj.map (F.map _)
  rw [smul_id_app,F.map_smul,F.map_id]

scoped instance {P Q : Type*} [Category.{h} P] [Category.{h} Q]
    [Preadditive P] [Preadditive Q] [Linear R P] [Linear R Q]
    (F : P ⥤ Q) [F.Additive] [F.Linear R] : (Obj.change F).Linear R := by
  unfold Obj.change
  infer_instance

end ObjLinear

section
open scoped ObjLinear

lemma Additive.preNat_smul {F G : P ⥤ Q} [F.Additive] [G.Additive] [F.Linear R]
    (r : R) (f : F ⟶ G) :
    preNat (C := AddCommGrpCat.{v}) (r • f) = r • preNat f := by
  ext X p : 5
  rw [NatTrans.app_smul,ObjLinear.smul_app]
  change X.obj.map (r • f.app p) = X.obj.map (F.map _) ≫ X.obj.map (f.app p)
  rw [← X.obj.map_comp,F.map_smul,F.map_id,Linear.smul_comp,Category.id_comp]

lemma Obj.changeNat_smul {P Q : Type*} [Category.{h} P] [Category.{h} Q]
    [Preadditive P] [Preadditive Q] [Linear R P] [Linear R Q]
    {F G : P ⥤ Q} [F.Additive] [G.Additive] [F.Linear R] (r : R) (f : F ⟶ G) :
    changeNat (r • f) = r • changeNat f := by
  unfold changeNat
  rw [Additive.preNat_smul,Additive.preNat_smul]

end

namespace RepBy

/- These lemmas allow the scalar structure on Obj to be specified. In
particular they apply with `open scoped ObjLinear`. -/

variable [Linear R (Obj P)] [(reps P).Linear R]
variable {X Y : Obj P} {x y : P} {s : RepBy X x} {t : RepBy Y y}

lemma Rel.smul {f : X ⟶ Y} {a : x ⟶ y} (h : s.Rel t f a) (r : R) :
    s.Rel t (r • f) (r • a) := by simp [Rel,h.hom]
variable (s t)

lemma send_smul (r : R) (f : X ⟶ Y) :
    s.send t (r • f) = r • s.send t f :=
  ((s.rel_send t f).smul r).send

lemma back_smul (r : R) (f : x ⟶ y) :
    s.back t (r • f) = r • s.back t f :=
  ((s.rel_back t f).smul r).back

end RepBy

variable {I T : Type*} [Category* T]

section
variable [HasLimitsOfShape (SharedCat.Chart I) P]

instance : (sections I P).Linear R where
  map_smul f r := by
    change limMap (r • f) = r • limMap f
    apply limit.hom_ext
    intro c
    rw [Linear.smul_comp]
    simp

instance : (sectionsFunctor I T P).Linear R where
  map_smul {X Y} f r := by
    ext d : 2
    exact (sections I P).map_smul r (f.app d)

lemma Γmap_smul {X Y : Sh I T P} (r : R) (f : X ⟶ Y) :
    Γmap (r • f) = r • Γmap f :=
  (sectionsFunctor I T P).map_smul r f
end
instance (F : P ⥤ Q) [F.Linear R] : (Sh.push (I := I) (T := T) F).Linear R where
  map_smul f r := by
    ext d c : 4
    exact F.map_smul r ((f.app d).app c)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer

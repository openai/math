import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.ConnectedComponents
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Topology.Category.TopCat.Basic
import OAI.CategoryTheory.BigradedDG.BarMappingCone
import OAI.CategoryTheory.BigradedDG.StrictCoend
import OAI.CategoryTheory.DGCat.CoYoneda

/-!
The Grothendieck construction takes a lax diagram of categories and bimodules to a single
differential graded category.
-/

/-! ## Unital bimodules -/

namespace OAI.CategoryTheory.DGCat.Bimodules

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
open DGCat

noncomputable section
variable {A B D : DGCategory}

structure UnitalBimodule (A B : DGCategory) extends Bimodule A.toSemicategory B.toSemicategory where
  unital : toBimodule.Unital A.units B.units

namespace UnitalBimodule
variable (P : UnitalBimodule A B) (Q : UnitalBimodule B D)

abbrev Map (P Q : UnitalBimodule A B) := Bimodule.Map P.toBimodule Q.toBimodule

namespace Map
variable {P Q} {W X Y Z : UnitalBimodule A B}

def id (x : UnitalBimodule A B) : Map x x := {
  f i j := (x.C i j).id
  right_natural := fun _ _ _ _ _ => rfl
  left_natural := fun _ _ _ _ _ => rfl }

def comp (k : Map W X) (u : Map X Y) : Map W Y := {
  f i j := (u.f i j).comp (k.f i j)
  right_natural := by simp [k.right_natural,u.right_natural]
  left_natural := by simp [k.left_natural,u.left_natural] }

@[ext] lemma ext {f g : Map X Y} (e : ∀ i j, f.f i j = g.f i j) : f = g := by
 cases f; cases g
 congr; exact funext (fun i => funext (e i))

end Map

instance : Category (UnitalBimodule A B) where
  Hom X Y := Map X Y
  id := Map.id
  comp := Map.comp
  id_comp f := by apply Map.ext; intro i j; rfl
  comp_id f := by apply Map.ext; intro i j; rfl
  assoc x y z := by apply Map.ext; intro i j; rfl

def IsQuasiIso {X Y : UnitalBimodule A B} (f : X ⟶ Y) : Prop :=
  ∀ a b, ((show Map X Y from f).f a b).QuasiIso

lemma isQuasiIso_id (x : UnitalBimodule A B) : IsQuasiIso (𝟙 x) :=
  fun _i _j => CochainMap.quasiIso_id _

lemma isQuasiIso_comp {X Y Z : UnitalBimodule A B} {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsQuasiIso f)
    (i : IsQuasiIso g) :
    IsQuasiIso (f ≫ g) :=
 fun a b => CochainMap.quasiIso_comp _ _ (h a b) (i a b)

end UnitalBimodule
end

end OAI.CategoryTheory.DGCat.Bimodules

/-! ## Bimodules perfect in the left variable -/

namespace OAI.CategoryTheory.DGCat.Bimodules

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
open DGCat
noncomputable section
variable {A B T : DGCategory}

inductive PerfectLeftModule (X : DGCategory) :
    (P : LeftModule X.toSemicategory) → P.Unital X.units → Prop
  | representable (x : X.Obj) : PerfectLeftModule X (X.toSemicategory.repr x) (X.toSemicategory.repr_unital X.units x)
  | acyclic (P : LeftModule X.toSemicategory) (unit) (prop : ∀ a, (P.C a).cx.Acyclic) : PerfectLeftModule X P unit
  | shift {P p} (d : Degree) (prop : PerfectLeftModule X P p) : PerfectLeftModule X (P.shiftDown d) (P.unit_down p d)
  | cone {P p Q q} (f : LeftModule.Morphism P Q) (i : PerfectLeftModule X P p) (j : PerfectLeftModule X Q q) : PerfectLeftModule X f.coneL (f.cone_unital p q)
  | target_of_cone {P p Q} (q) (f : LeftModule.Morphism P Q) (i : PerfectLeftModule X P p) (j : PerfectLeftModule X f.coneL (f.cone_unital p q)) : PerfectLeftModule X Q q
  | source_of_cone {P Q q} (p) (f : LeftModule.Morphism P Q) (j : PerfectLeftModule X Q q) (i : PerfectLeftModule X f.coneL (f.cone_unital p q)) : PerfectLeftModule X P p
  | retract {P Q q} (p) (s : LeftModule.Morphism P Q) (b : LeftModule.Morphism Q P) (h : (b.comp s).ObjectwiseQuasi)
    (t : PerfectLeftModule X Q q) : PerfectLeftModule X P p
  | source_of_quasiIso {P Q q} (p) (e : LeftModule.Morphism P Q) (h : e.ObjectwiseQuasi) (v : PerfectLeftModule X Q q) : PerfectLeftModule X P p
  | target_of_quasiIso {P p Q} (q) (e : LeftModule.Morphism P Q) (h : e.ObjectwiseQuasi) (v : PerfectLeftModule X P p) : PerfectLeftModule X Q q

def LeftPerfect {A B : DGCategory} (f : UnitalBimodule A B) : Prop :=
  ∀ a, PerfectLeftModule B (f.toBimodule.left a) (f.unital.b a)

structure LeftPerfectBimodule (A B : DGCategory) where
  bimodule : UnitalBimodule A B
  leftPerfect : LeftPerfect bimodule

instance : CategoryTheory.Category (LeftPerfectBimodule A B) where
  Hom a b := {f : a.bimodule ⟶ b.bimodule // UnitalBimodule.IsQuasiIso f}
  id a := ⟨𝟙 a.bimodule, UnitalBimodule.isQuasiIso_id _⟩
  comp x y := ⟨x.val ≫ y.val, UnitalBimodule.isQuasiIso_comp x.property y.property⟩
  id_comp _x := Subtype.ext (Category.id_comp _)
  comp_id _x := Subtype.ext (Category.comp_id _)
  assoc _x _y _z := Subtype.ext (Category.assoc ..)

end

end OAI.CategoryTheory.DGCat.Bimodules

namespace OAI.CategoryTheory

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
noncomputable section
namespace DGCat.Modules
open DGCat Bimodules

structure LaxDiagram (J : Type) [SmallCategory J] where
 fiber : J → DGCategory
 transition : ∀ {i j}, (i ⟶ j) → UnitalBimodule (fiber i) (fiber j)
 μ : ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) (x y z), Pairing ((transition g).C y z) ((transition f).C x y) ((transition (f ≫ g)).C x z)
 η : ∀ {i} x y, Hom ((fiber i).homComplex x y) ((transition (𝟙 i)).C x y)

 id_comp : ∀ {i j a b c} (f : i ⟶ j) x v,
   let k : (𝟙 i ≫ f) = f := Category.id_comp f
   (k ▸ (μ (𝟙 i) f a b c).e x (η a b v)) = ((transition f).rightAct a b c).e x v
 comp_id : ∀ {i j a b c} (f : i ⟶ j) v x,
   let k : (f ≫ 𝟙 j) = f := Category.comp_id f
   (k ▸ (μ f (𝟙 j) a b c).e (η b c v) x) = ((transition f).leftAct a b c).e v x
 assoc : ∀ {i j k l a b c d} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) z y x,
   let e : f ≫ g ≫ h = (f ≫ g) ≫ h := (Category.assoc ..).symm
   (((μ (f ≫ g) h a c d).e z ((μ f g a b c).e y x)) : ((transition ((f ≫ g) ≫ h)).C a d)) =
    e ▸ (μ f (g ≫ h) a b d).e ((μ g h b c d).e z y) x

 unit_rightAct : ∀ i x y z v w,
    ((transition (𝟙 i)).rightAct x y z).e (η y z v) w = η x z (((fiber i).comp x y z).e v w)

namespace LaxDiagram
variable {J : Type} [SmallCategory J] (L : LaxDiagram J)

private lemma inclusion_congr {I : Type} (A : I → Cochain) {i j} {x : A i} {y : A j} (h : i = j)
    (z : h ▸ x = y) :
    Coprod.put A i x = Coprod.put A j y := by
  subst h; obtain rfl : x = y := z; rfl

abbrev TotalObj := Σ i, (L.fiber i).Obj

abbrev homSummand (x y : L.TotalObj) (f : x.1 ⟶ y.1) := (L.transition f).C x.2 y.2

private abbrev inclusion {a b : L.TotalObj} (f : a.1 ⟶ b.1) := Coprod.put (L.homSummand a b) f

def totalComp (a b c : L.TotalObj) :
    Pairing (coprod (L.homSummand b c)) (coprod (L.homSummand a b)) (coprod (L.homSummand a c)) :=
  Coprod.onLeft fun g => Coprod.right fun f => (L.μ f g a.2 b.2 c.2).post
    (Coprod.put (L.homSummand a c) (f ≫ g))

@[simp] lemma totalComp_inclusion (a b c) (f : a.1 ⟶ b.1) (g : b.1 ⟶ c.1) (y x) :
   (L.totalComp a b c).e (L.inclusion g y) (L.inclusion f x) = L.inclusion (f ≫ g) ((L.μ f g a.2 b.2 c.2).e y x) := by simp [inclusion,totalComp]

lemma totalComp_rightAct (a b c) (g : a ⟶ b) {x : (L.fiber a).Obj} {y : (L.fiber b).Obj} w
    (t : (L.fiber a).homComplex x c) :
    let A : L.TotalObj := ⟨a, x⟩
    let B : L.TotalObj := ⟨a, c⟩
    let C : L.TotalObj := ⟨b, y⟩
    (L.totalComp A B C).e (Coprod.put _ g w) (Coprod.put _ (𝟙 a) (L.η x c t)) =
     Coprod.put _ g (((L.transition g).rightAct x c y).e w t) := by
  simp only [totalComp, Coprod.use_onLeft, Coprod.right_put, Pairing.e_post]
  apply inclusion_congr _ (Category.id_comp g); exact (L.id_comp g w t)

lemma totalComp_leftAct (a b c) (g : a ⟶ b) {x : (L.fiber a).Obj} {y : (L.fiber b).Obj}
    (v : (L.fiber b).homComplex c y) w :
    let A : L.TotalObj := ⟨a, x⟩
    let B : L.TotalObj := ⟨b, c⟩
    let C : L.TotalObj := ⟨b, y⟩
    (L.totalComp A B C).e (Coprod.put _ (𝟙 b) (L.η c y v)) (Coprod.put _ g w) =
     Coprod.put _ g (((L.transition g).leftAct x c y).e v w) := by
  simp only [totalComp, Coprod.use_onLeft, Coprod.right_put, Pairing.e_post]
  apply inclusion_congr _ (Category.comp_id g); exact (L.comp_id g v w)

set_option maxHeartbeats 1200000 in
def grothendieck : DGCategory where
 Obj := L.TotalObj
 homComplex a b := coprod (L.homSummand a b)
 comp := L.totalComp
 assoc' := @fun a b c d z y x => by
   induction x using Coprod.induction with
   | _zero => simp
   | _add => simp only [map_add, *]
   | _put f x =>
      induction y using Coprod.induction with
      | _zero => simp
      | _add => simp only [map_add,LinearMap.add_apply, *]
      | _put g y =>
         induction z using Coprod.induction with
         | _zero => simp
         | _add => simp only [map_add,LinearMap.add_apply, *]
         | _put h z =>
             simp only [totalComp, Coprod.use_onLeft, Coprod.right_put, Pairing.e_post]
             exact (inclusion_congr _ (Category.assoc f g h).symm ((L.assoc f g h z y x).symm)).symm
 units := {
   u := fun a => Coprod.put _ (𝟙 a.1) (L.η a.2 a.2 ((L.fiber a.1).unit _))
   deg := fun a => (Coprod.put (L.homSummand a a) _).preservesDegree ((L.η a.2 _).preservesDegree (L.fiber _).unit_deg)
   d := fun a=> by simp only [← CochainMap.commute_d, DGCategory.unit_closed,CochainMap.map_zero]
   before := fun a b x => by
     induction x using Coprod.induction with
     | _zero => simp
     | _add => simp [*]
     | _put g x =>
        rw [L.totalComp_rightAct]; exact congrArg (fun v => L.inclusion (a := a) (b := b) g v) ((L.transition g).unital.a b.2 a.2 x)
   after := fun a b x => by
     induction x using Coprod.induction with
     | _zero => simp
     | _add => simp [*]
     | _put f x =>
        rw [L.totalComp_leftAct]; exact congrArg (fun v => L.inclusion (a := a) (b := b) f v) ((L.transition f).unital.b a.2 b.2 x) }

end LaxDiagram
end DGCat.Modules
end

end OAI.CategoryTheory

namespace OAI.CategoryTheory.DGCat.Modules

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory

noncomputable section
open DGCat Bimodules
namespace LaxDiagram
variable {J : Type} [SmallCategory J] (L : LaxDiagram J)

abbrev fiberObj (i) (x : (L.fiber i).Obj) : L.grothendieck.Obj := ⟨i, x⟩

abbrev summandMap {x y : L.grothendieck.Obj} (f : x.1 ⟶ y.1) :
    Hom (L.homSummand x y f) (L.grothendieck.homComplex x y) :=
  Coprod.put _ _

@[simp] lemma summandMap_comp (a b c : L.grothendieck.Obj) (f : a.1 ⟶ b.1) (g : b.1 ⟶ c.1) (y x) :
   (L.grothendieck.comp a b c).e (L.summandMap g y) (L.summandMap f x) = L.summandMap (f ≫ g)
     ((L.μ f g a.2 b.2 c.2).e y x) :=
    L.totalComp_inclusion a b c f g y x

lemma injective_summandMap {a b : L.grothendieck.Obj} (f : a.1 ⟶ b.1) :
    Function.Injective (fun x => L.summandMap f x) := by
  classical
  intro x y h
  exact DirectSum.of_injective (β := fun i => (L.homSummand a b i).V) f h

/-- Inclusion of a fiber into the Grothendieck construction. -/
def fiberInclusion (i : J) : DGFunctor (L.fiber i) L.grothendieck where
 obj := L.fiberObj i
 map x y := (L.summandMap (x := ⟨i, x⟩) (y := ⟨i, y⟩) (𝟙 i)).comp (L.η x y)
 map_comp := @fun a b c x y => by
   simp only [CochainMap.comp_apply]
   change _ = (L.totalComp ⟨i, a⟩ ⟨i, b⟩ ⟨i, c⟩).e _ _
   symm; exact (L.totalComp_rightAct i i b (𝟙 i) (x := a) (y := c) (L.η b c x) y).trans (congrArg (fun v => L.summandMap (x := L.fiberObj i a) (y := L.fiberObj i c) (𝟙 i) v) (L.unit_rightAct i a b c x y))
 map_unit x := rfl

lemma summandMap_comp_fiber {i j} (f : i ⟶ j) (a : (L.fiber i).Obj) (b : (L.fiber i).Obj)
    (c : (L.fiber j).Obj) x v :
    (L.grothendieck.comp (L.fiberObj i a) (L.fiberObj i b) (L.fiberObj j c)).e (L.summandMap f x)
      ((L.fiberInclusion i).map a b v) =
      L.summandMap f (((L.transition f).rightAct a b c).e x v) := L.totalComp_rightAct i j b f x v

lemma fiber_comp_summandMap {i j} (f : i ⟶ j) (a : (L.fiber i).Obj) (b : (L.fiber j).Obj)
    (c : (L.fiber j).Obj) x v :
    (L.grothendieck.comp (L.fiberObj i a) (L.fiberObj j b) (L.fiberObj j c)).e
      ((L.fiberInclusion j).map b c v) (L.summandMap f x) =
      L.summandMap f (((L.transition f).leftAct a b c).e v x) := L.totalComp_leftAct i j b f v x

private theorem balanced_summandMap {i j k} (f : i ⟶ j) (g : j ⟶ k) a b b' c y r x :
     L.summandMap (x := L.fiberObj _ a) (y := L.fiberObj _ c) (f ≫ g)
       ((L.μ f g a b c).e (((L.transition g).rightAct b b' c).e y r) x) =
     L.summandMap (f ≫ g) ((L.μ f g a b' c).e y (((L.transition f).leftAct a b b').e r x)) := by
  erw [← L.summandMap_comp (fiberObj L i a) (fiberObj L j b) (fiberObj L k c) f g,
      ← L.summandMap_comp (fiberObj L i a) (fiberObj L j b') (fiberObj L k c) f g,
      ← L.summandMap_comp_fiber, ← L.fiber_comp_summandMap, L.grothendieck.assoc']

lemma balanced {i j k} (f : i ⟶ j) (g : j ⟶ k) a b b' c y r x :
     (L.μ f g a b c).e (((L.transition g).rightAct b b' c).e y r) x =
     (L.μ f g a b' c).e y (((L.transition f).leftAct a b b').e r x) :=
 L.injective_summandMap (a := L.fiberObj i a) (b := L.fiberObj k c) _
   (L.balanced_summandMap f g a b b' c y r x)

def compPairing {i j k} (f : i ⟶ j) (g : j ⟶ k) x z : CoendPair
    ((L.transition f).barData (L.transition g).toBimodule x z) ((L.transition (f ≫ g)).C x z) where
 p b := L.μ f g x b z
 is_balanced := by
   intro a b q w e
   exact L.balanced f g x a b z q w e

def IsMoritaDiagram : Prop :=
 (∀ {i j} (f : i ⟶ j), LeftPerfect (L.transition f)) ∧
 (∀ i a b, (L.η (i := i) a b).QuasiIso) ∧
 ∀ {i j k} (f : i ⟶ j) (g : j ⟶ k) x z, (L.compPairing f g x z).augment.QuasiIso

end LaxDiagram
end

end OAI.CategoryTheory.DGCat.Modules

namespace OAI.CategoryTheory.DGCat.Modules

open DGCat Bimodules BigradedDG _root_.CategoryTheory OAI.Algebra.BigradedComplex
open _root_.CategoryTheory.Limits
open scoped Prod _root_.CategoryTheory
noncomputable section

namespace LaxDiagram
variable {J : Type} [SmallCategory J]
variable (L : Modules.LaxDiagram J) (e : L.IsMoritaDiagram) {A T B C : DGCategory}

def graphBimodule {A B : DGCategory} (F : DGFunctor A B) : UnitalBimodule B A where
 C a b := B.homComplex a (F.obj b)
 leftAct a b c := (B.comp a (F.obj b) (F.obj c)).arg₁ (F.map b c)
 rightAct a b c := B.comp a b (F.obj c)
 assocLeft a := @fun i j k f g t => by simp only [Pairing.e_arg₁,F.map_comp]; exact B.assoc' ..
 assocRight b := @fun i k p => B.assoc' i k p
 assoc' := @fun a b i j p q r => by simp only [Pairing.e_arg₁]; exact (B.assoc' ..).symm
 unital := {
   a := fun _ _ _ => B.id_comp _ ,
   b := fun b a x => by
     change ((B.comp _ _ _).arg₁ (F.map _ _)).e _ x = x
     simp only [Pairing.e_arg₁, F.map_unit]; exact B.comp_id _ }

end LaxDiagram

end

end OAI.CategoryTheory.DGCat.Modules

namespace OAI.CategoryTheory.DGCat.Modules.LaxDiagram

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
open DGCat Bimodules
open BigradedDG.StrictCoend
noncomputable section

structure UnitalRightModule (A : DGCategory) extends RightModule A.toSemicategory where
 unital : toRightModule.Unital A.units

namespace UnitalRightModule
variable {A B C : DGCategory}

instance : Category (UnitalRightModule A) where
 Hom P Q := P.toRightModule.Morphism Q.toRightModule
 comp f g := g.comp f
 id X := {
    hom := fun x => (X.C x).id
    naturality := fun _ _ _ _ => rfl }
 id_comp := @fun x y f=> by rfl
 comp_id := @fun x y f=> by rfl
 assoc := @fun x y z w a b c=> by rfl

@[inline] abbrev ofBimodule (P : UnitalBimodule A B) (b : B.Obj) : UnitalRightModule A where
 toRightModule := P.right b
 unital := P.unital.a b

variable (F : DGFunctor A B)

abbrev graph := (LaxDiagram.graphBimodule F).toBimodule

end UnitalRightModule

end

end OAI.CategoryTheory.DGCat.Modules.LaxDiagram

namespace OAI.CategoryTheory.DGCat.Modules.LaxDiagram

open OAI.Algebra.BigradedComplex BigradedDG _root_.CategoryTheory
open DGCat Bimodules BigradedDG.Bimodule BigradedDG.Bimodule.Map
open BigradedDG.StrictCoend
noncomputable section

open UnitalRightModule
variable {A B : DGCategory} {J : Type} [SmallCategory J] (L : LaxDiagram J)
  (X : UnitalRightModule L.grothendieck)

open BigradedDG.StrictCoend.BimoduleComposition
namespace UnitalRightModule

open TensorUnit

def asBimodule (X : UnitalRightModule A) : UnitalBimodule A oneObj where
 C a _ := X.C a
 leftAct a _ _ := scalarAction _
 rightAct a b _ := X.act _ _
 assoc' := @fun a b i j q y p => by
   change (X.act i j).e ((q : ℂ) • y) p = (q : ℂ) • (X.act i j).e y p
   rw [map_smul, LinearMap.smul_apply]
 assocLeft := @fun a i j k f g x => by
   change (f : ℂ) • ((g : ℂ) • x) = ((f : ℂ)*g) • x; exact (mul_smul ..).symm
 assocRight := @fun i j k _ x y z => X.assoc' x y z
 unital := by constructor; exact fun i=> X.unital; exact fun i j x=> one_smul ℂ x

end UnitalRightModule

end

end OAI.CategoryTheory.DGCat.Modules.LaxDiagram

import Mathlib.CategoryTheory.Monoidal.Comon_
import OAI.CategoryTheory.BigradedDG.SymmetricMonoidal
import OAI.CategoryTheory.DGCat.DoldKan
import OAI.CategoryTheory.DGCat.Grothendieck
import OAI.CategoryTheory.DGCat.ProductTotalization

/-!
The commuting actions on a bimodule give a right action of the tensor product of one semicategory
with the opposite of the other.
-/

namespace OAI.CategoryTheory.BigradedDG.Bimodule.Enveloping

open OAI.Algebra.BigradedComplex
open _root_.CategoryTheory
noncomputable section
section
open LinearMap
variable {A B : Semicategory}
variable (P : Bimodule A B)

abbrev opposite (A : Semicategory) : Semicategory where
  Obj := A.Obj
  homComplex a b := A.homComplex b a
  comp a b c := (A.comp c b a).braided
  assoc' x y z := A.op.assoc' x y z

namespace Restriction

abbrev oppositeAction (a i j) : Pairing (P.C a j) ((opposite B).homComplex i j) (P.C a i) :=
  (P.leftAct a j i).braided

lemma opposite_comp (a i j k) :
    ∀ x (y : (opposite B).homComplex j k) (z : (opposite B).homComplex i j),
    (oppositeAction P a i k).e x (((opposite B).comp i j k).e y z) =
      (oppositeAction P a i j).e ((oppositeAction P a j k).e x y) z := by
  intro x y z
  exact Pairing.braided_assoc (B.comp k j i)
    (P.leftAct a k j) (P.leftAct a k i) (P.leftAct a j i) (fun u v w => (P.assocLeft a u v w).symm) z y x

lemma actions_commute (i j a b x) {p q y z} (hy : y ∈ (A.homComplex i j).G p)
    (hz : z ∈ ((opposite B).homComplex a b).G q) :
    (P.rightAct i j a).e ((oppositeAction P j a b).e x z) y =
    koszulSign p q • (oppositeAction P i a b).e ((P.rightAct i j b).e x y) z := by
  induction x using (P.C j b).cx.toGrading.induction with
  | A => simp only [map_add,LinearMap.add_apply,smul_add, *]
  | H r x h =>
    erw [Pairing.braided_apply (P.leftAct j b a) hz h, map_smul, LinearMap.smul_apply, P.assoc',
      Pairing.braided_apply (P.leftAct i b a) hz ((P.rightAct i j b).deg h hy), koszulSign_add, smul_smul, koszulSign_comm q p]
    rw [mul_left_comm, koszulSign_sq, mul_one]

abbrev asModule : RightModule (A.prod (opposite B)) where
  C q := P.C q.1 q.2
  act a b := (P.rightAct a.1 b.1 b.2).compose (oppositeAction P a.1 a.2 b.2)
  assoc' := @fun s t u x y z => by
    induction y using Tensor.ind with
    | ha => simp only [map_add, LinearMap.add_apply, *]
    | hp y v i j hy hv =>
      induction z using Tensor.ind with
      | ha => simp only [map_add, *]
      | hp z w k l hz hw =>
        rw [Semicategory.comp_product _ _ _ hv hz, map_smul, Pairing.compose_prod,
            Pairing.compose_prod, Pairing.compose_prod,
          Restriction.actions_commute P _ _ _ _ _ hz hv]
        erw [P.assocRight, opposite_comp]
        rw [map_smul, LinearMap.smul_apply, koszulSign_comm j k]

end Restriction

end
namespace Restriction
section signs
open LinearMap
variable {X₁ X₂ Y₁ Z Y₂ : Cochain}

theorem flip_square' {p : Pairing X₂ X₁ Y₁} {g : Pairing Z X₁ Y₂}
    (f : Hom X₂ Z) (t : Hom Y₁ Y₂) (h : ∀ x y, t (p.e y x) = g.e (f y) x) :
    ∀ y x, t (p.braided.e x y) = g.braided.e x (f y) := by
  intro y x
  induction y using X₂.cx.toGrading.induction with
  | A => simp only [map_add,CochainMap.map_add, *]
  | H i y k =>
    induction x using X₁.cx.toGrading.induction with
    | A => simp only [map_add,LinearMap.add_apply,CochainMap.map_add, *]
    | H j x hx => erw [Pairing.braided_apply _ k hx,Pairing.braided_apply _ (f.preservesDegree k) hx,CochainMap.map_smul]; rw [h]; rfl

end signs
variable {A B : Semicategory}
variable {P Q R : Bimodule A B}
variable (U : A.Units) (V : B.Units)
open LinearMap

theorem opposite_unit (u : P.Unital U V) (i b) (x : P.C i b) :
    (oppositeAction P i b b).e x (V.u b) = x := by
  induction x using (P.C i b).cx.toGrading.induction with
  | A => simp [*]
  | H => erw [Pairing.braided_apply _ (V.deg _) ‹_›, zero_koszulSign,one_smul]; exact u.b _ _ _

@[simp] lemma module_action (a b : (A.prod (opposite B)).Obj) (z x y) : ((asModule P).act a b).e z
    ((product _ _).e x y) = (oppositeAction _ _ _ _).e ((P.rightAct a.1 b.1 b.2).e z x) y := rfl

@[simp] lemma restrict_right (h : P.Unital U V) (a b i z x) :
    ((asModule P).act (a,i) (b,i)).e z ((product _ _).e x (V.u i)) = (P.rightAct a b i).e z x := by rw [module_action,opposite_unit _ _ h]

@[simp] lemma restrict_left (h : P.Unital U V) (a i j z x) :
    ((asModule P).act (a, j) (a, i)).e z ((product _ _).e (U.u a) x) =
      (oppositeAction _ _ _ _).e z x := by
  rw [module_action];erw [h.a _ _ z]

def toBimoduleMap (p : P.Unital U V) (q : Q.Unital U V) (f : RightModule.Morphism (asModule P)
      (asModule Q)) :
    Map P Q where
  f i j := f.hom (i, j)
  right_natural i j b z t := by
    have h := f.naturality (i, b) (j, b) z ((product _ _).e t (V.u b)); erw [restrict_right U V p, restrict_right U V q] at h; exact h
  left_natural a i j z t := by
    have h (y : P.C a i) (x : B.homComplex i j) :
        f.hom (a, j) ((oppositeAction P a j i).e y x) = (oppositeAction Q a j i).e
          (f.hom (a, i) y) x := by
      have l := f.naturality (a, j) (a, i) y ((product (A.homComplex a a) (B.homComplex i j)).e (U.u a) x); rw [restrict_left U V p a i j y x, restrict_left U V q a i j (f.hom _ y) x] at l; exact l
    have v :=
      flip_square' (p := oppositeAction P a j i) (g := oppositeAction Q a j i) (f := f.hom (a, i))
        (t := f.hom (a, j)) (h := fun x y => h y x) t z
    erw [Pairing.braided_braided, Pairing.braided_braided] at v
    exact v

end Restriction

end

end OAI.CategoryTheory.BigradedDG.Bimodule.Enveloping

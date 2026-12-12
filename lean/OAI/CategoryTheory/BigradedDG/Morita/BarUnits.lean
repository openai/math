import OAI.CategoryTheory.BigradedDG.Morita.BimoduleComposition
import OAI.CategoryTheory.DGCat.CoYoneda

/-!
Augmentation of the two-sided bar complex gives left and right unit isomorphisms for composition of
bimodules.
-/

/-! ## Maps out of the bar -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

open DGCat.BarUnit

/-- Data for a strict map out of a bar using just length zero. -/
structure BalancedPairing (P : Morita.Bimodule A B) (Q : Morita.Bimodule B C)
    (R : Morita.Bimodule A C) where
  pairing : ∀ i j k, Pairing (P.c i j) (Q.c j k) (R.c i k)
  balance : ∀ i j j' k x a y,
    (pairing i j k).e ((P.pairRight i j' j).e x a) y =
    (pairing i j' k).e x ((Q.pairLeft j j' k).e a y)
  left : ∀ i i' j k a x y,
    (pairing i' j k).e ((P.pairLeft i i' j).e a x) y =
    (R.pairLeft i i' k).e a ((pairing i j k).e x y)
  right : ∀ i j k k' x y a,
    (pairing i j k').e x ((Q.pairRight j k k').e y a) =
    (R.pairRight i k k').e ((pairing i j k).e x y) a

namespace BalancedPairing
variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule A C}
    (d : BalancedPairing P Q R) {i : I} {j : J} {k : K}

def pair (i k) : CoendPair (Q.underlying.barData P.underlying k i) (R.c i k) where
  p j := d.pairing i j k
  is_balanced := @fun _ _ => d.balance _ _ _ _

def barMap : BimoduleMap (P ⊚ Q) R :=
  ⟨augmentBimodule _ _ _ (fun k i => d.pair i k)
    (fun _ _ _ _ => d.left _ _ _ _) (fun _ _ _ _ => d.right _ _ _ _)⟩

lemma barMap_app (x : P.c i j) (y : Q.c j k) :
    d.barMap.app i k ((P.insertPair Q i j k).e x y) = (d.pairing i j k).e x y :=
  (d.pair i k).augment_at0 j x y

lemma barPairing (x : P.cohomology i j) (y : Q.cohomology j k) :
    d.barMap.mapCohomology (x ⋈ y) = (d.pairing i j k).H.e x y := by
  obtain ⟨x, _, rfl⟩ := (P.c ..).surj x
  obtain ⟨y, _, rfl⟩ := (Q.c ..).surj y
  exact Cochain.cl_congr _ (d.barMap_app x y)

end BalancedPairing

namespace Bimodule
variable (P : Morita.Bimodule A B) {i i' : I} {j j' : J}

def leftBalancedPairing : BalancedPairing A.diagonal P P where
  pairing i' i j := P.pairLeft i i' j
  balance _ _ _ _ _ _ _ := (P.underlying.assocLeft ..).symm
  left _ _ _ _ _ _ _ := (P.underlying.assocLeft ..).symm
  right _ _ _ _ _ _ _ := (P.underlying.assoc' ..).symm

def rightBalancedPairing : BalancedPairing P B.diagonal P where
  pairing i j j' := P.pairRight i j j'
  balance _ _ _ _ _ _ _ := (P.underlying.assocRight ..).symm
  left _ _ _ _ _ _ _ := P.underlying.assoc' ..
  right _ _ _ _ _ _ _ := P.underlying.assocRight ..

def leftAug : BimoduleMap (A.diagonal ⊚ P) P := P.leftBalancedPairing.barMap

def rightAug : BimoduleMap (P ⊚ B.diagonal) P := P.rightBalancedPairing.barMap

lemma leftAug_quasi : P.leftAug.QuasiIso :=
  fun i j => quasi_rightAugmentation P.underlying P.unital j i

lemma rightAug_quasi : P.rightAug.QuasiIso :=
  fun i j => quasi_leftAugmentation P.underlying P.unital j i

lemma leftAug_app (a : A.homComplex i i') (x : P.c i j) :
    P.leftAug.app i' j ((A.diagonal.insertPair P i' i j).e a x) =
      (P.pairLeft i i' j).e a x :=
  P.leftBalancedPairing.barMap_app a x

lemma rightAug_app (x : P.c i j) (a : B.homComplex j' j) :
    P.rightAug.app i j' ((P.insertPair B.diagonal i j j').e x a) =
      (P.pairRight i j j').e x a :=
  P.rightBalancedPairing.barMap_app x a

lemma leftAug_barPairing (a : A.diagonal.cohomology i' i) (x : P.cohomology i j) :
    P.leftAug.mapCohomology (a ⋈ x) = (show A.cohomHom i i' from a) ▷ x :=
  P.leftBalancedPairing.barPairing a x

lemma rightAug_barPairing (x : P.cohomology i j) (a : B.diagonal.cohomology j j') :
    P.rightAug.mapCohomology (x ⋈ a) = x ◁ (show B.cohomHom j' j from a) :=
  P.rightBalancedPairing.barPairing x a

def leftUnit : DerivedEquivalence (A.diagonal ⊚ P) P :=
  P.leftAug.toDerivedIso P.leftAug_quasi

def rightUnit : DerivedEquivalence (P ⊚ B.diagonal) P :=
  P.rightAug.toDerivedIso P.rightAug_quasi

lemma leftUnit_barPairing (a : A.diagonal.cohomology i' i) (x : P.cohomology i j) :
    P.leftUnit.cohomMap (a ⋈ x) = (show A.cohomHom i i' from a) ▷ x := by
  rw [leftUnit, BimoduleMap.toDerivedIso_h, leftAug_barPairing]

lemma rightUnit_barPairing (x : P.cohomology i j) (a : B.diagonal.cohomology j j') :
    P.rightUnit.cohomMap (x ⋈ a) = x ◁ (show B.cohomHom j' j from a) := by
  rw [rightUnit, BimoduleMap.toDerivedIso_h, rightAug_barPairing]

lemma leftUnit_symm (x : P.cohomology i j) :
    P.leftUnit.symm.cohomMap x = A.diagonalUnit i ⋈ x := by
  apply (P.leftUnit.bijective i j).injective
  rw [Zigzag.apply_symm, leftUnit_barPairing]
  exact (one_leftAction x).symm

lemma rightUnit_symm (x : P.cohomology i j) :
    P.rightUnit.symm.cohomMap x = x ⋈ B.diagonalUnit j := by
  apply (P.rightUnit.bijective i j).injective
  rw [Zigzag.apply_symm, rightUnit_barPairing]
  exact (rightAction_one x).symm

end Bimodule

end

end OAI.CategoryTheory.BigradedDG.Morita

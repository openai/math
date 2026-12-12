import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.DGCat.TensorAugmentation

/-!
A balanced pairing that induces a quasi-isomorphism and preserves the marked elements realizes the
composition of pointed bimodules.
-/

/-! `CompositionEquivalence` is the data of a pointed derived tensor identification via a strict
augmentation. -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K I' J' K' : Type}
variable {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {A' : IndexedCategory I'} {B' : IndexedCategory J'} {C' : IndexedCategory K'}
variable {i : I} {j : J} {k : K} {i' : I'} {j' : J'} {k' : K'}

section tensor
variable {X Y Z X' Y' Z' : Cochain} (p : Pairing X Y Z) (q : Pairing X' Y' Z')

lemma tensorPair_of_degree_zero_left (x) {x'} (hx : x' ∈ X'.G 0) (y y') :
    (Tensor.pair p q).e ((product X X').e x x') ((product Y Y').e y y') =
      (product Z Z').e (p.e x y) (q.e x' y') := by
  induction y using Y.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hy => rw [Tensor.pair_eq _ _ hx hy, zero_koszulSign, one_smul]

lemma tensorPair_of_degree_zero_right (x x') {y} (hy : y ∈ Y.G 0) (y') :
    (Tensor.pair p q).e ((product X X').e x x') ((product Y Y').e y y') =
      (product Z Z').e (p.e x y) (q.e x' y') := by
  induction x' using X'.cx.toGrading.induction with
  | A => simp [*]
  | H _ _ hx => rw [Tensor.pair_eq _ _ hx hy, koszulSign_zero, one_smul]

lemma crossProduct_pair_of_degree_zero (x : Cohomology X) {x' : Cohomology X'}
    (g : Homogeneous 0 x') (y y') :
    (Tensor.pair p q).H.e (crossProduct x x') (crossProduct y y') = crossProduct (p.H.e x y)
      (q.H.e x' y') := by
  obtain ⟨_, _, rfl⟩ := X.surj x
  obtain ⟨_, _, rfl⟩ := Y.surj y
  obtain ⟨_, _, rfl⟩ := Y'.surj y'
  rw [← g.representative.class_eq]
  exact Cochain.cl_congr _ (tensorPair_of_degree_zero_left _ _ _ g.representative.degree _ _)

end tensor

namespace BalancedPairing
variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule B C} {R : Morita.Bimodule A C}
  {P' : Morita.Bimodule A' B'} {Q' : Morita.Bimodule B' C'} {R' : Morita.Bimodule A' C'}
  (d : BalancedPairing P Q R) (d' : BalancedPairing P' Q' R')

def tensor : BalancedPairing (P.tensor P') (Q.tensor Q') (R.tensor R') where
  pairing i j k := Tensor.pair (d.pairing i.1 j.1 k.1) (d'.pairing i.2 j.2 k.2)
  balance _ _ _ _ := Tensor.pair_square (d.balance _ _ _ _) (d'.balance _ _ _ _)
  left _ _ _ _ := Tensor.pair_square (d.left _ _ _ _) (d'.left _ _ _ _)
  right _ _ _ _ x y z :=
    (Tensor.pair_square (fun _ _ _ => (d.right ..).symm) (fun _ _ _ => (d'.right ..).symm) x y z).symm

lemma tensor_quasi (h : d.barMap.QuasiIso) (h' : d'.barMap.QuasiIso) :
    (d.tensor d').barMap.QuasiIso :=
  fun i k => DGCat.ExternalTensor.CoendPairing.quasi_tensorPair (A := B.toCategory)
    (B := B'.toCategory)
    (R := P.underlying.right i.1) (Q := P'.underlying.right i.2)
    (Q.underlying.left k.1) (Q'.underlying.left k.2)
    (d.pair i.1 k.1) (d'.pair i.2 k.2)
    (Q.unital.b _) (P.unital.a _) (Q'.unital.b _) (P'.unital.a _)
    (h i.1 k.1) (h' i.2 k.2)

end BalancedPairing

namespace PointedBimodule

/-- Identification of the tensor, via length-zero augmentation. -/
structure CompositionEquivalence (P : PointedBimodule A B i j) (Q : PointedBimodule B C j k)
    (R : PointedBimodule A C i k) where
  pairing : BalancedPairing P.bimodule Q.bimodule R.bimodule
  quasi : pairing.barMap.QuasiIso
  point : (pairing.pairing i j k).H.e P.point Q.point = R.point

variable {P : PointedBimodule A B i j} {Q : PointedBimodule B C j k} {R : PointedBimodule A C i k}
  {P' : PointedBimodule A' B' i' j'} {Q' : PointedBimodule B' C' j' k'}
    {R' : PointedBimodule A' C' i' k'}

namespace CompositionEquivalence

def toEquivalence (v : CompositionEquivalence P Q R) : PointedEquivalence (P.comp Q) R where
  map := v.pairing.barMap.toDerivedIso v.quasi
  map_point := by
    rw [BimoduleMap.toDerivedIso_h]
    exact (v.pairing.barPairing ..).trans v.point

def tensor (v : CompositionEquivalence P Q R) (w : CompositionEquivalence P' Q' R') :
    CompositionEquivalence (P.externalTensor P') (Q.externalTensor Q') (R.externalTensor R') where
  pairing := v.pairing.tensor w.pairing
  quasi := BalancedPairing.tensor_quasi _ _ v.quasi w.quasi
  point :=
    (crossProduct_pair_of_degree_zero _ _ _ P'.point_degree _ _).trans
      (congrArg₂ (fun x y => crossProduct x y) v.point w.point)

def left (P : PointedBimodule A B i j) : CompositionEquivalence (A.identity.pointedAt i) P P where
  pairing := P.bimodule.leftBalancedPairing
  quasi := P.bimodule.leftAug_quasi
  point := one_leftAction _

def right (P : PointedBimodule A B i j) : CompositionEquivalence P (B.identity.pointedAt j) P where
  pairing := P.bimodule.rightBalancedPairing
  quasi := P.bimodule.rightAug_quasi
  point := rightAction_one _

end CompositionEquivalence

end PointedBimodule

section price

lemma Bimodule.shiftsBound_representsColumn (P : Morita.Bimodule A B)
    (h : ∀ j, ∃ i, ∃ t : P.cohomology i j, Bimodule.RepresentsColumn t) : P.ShiftsBound 0 := by
  intro M n low _ j
  obtain ⟨i, t, g⟩ := h j
  let p : PointedBimodule A B i j := ⟨P, t, g.gr⟩
  have b : Function.Bijective (p.pairRight M) := g.barPairing_bij M ()
  rw [add_zero]
  exact (ConeBound.of_bij b).vanishesBelow (low ..)

namespace PointedBimodule
variable {P : PointedBimodule A B i j} {n : ℤ}

lemma cofiberBound_corepresentable (g : Bimodule.RepresentsColumn P.point) : P.CofiberBound n :=
  fun M _ _ => ConeBound.of_bij (g.barPairing_bij M ())

def asRestriction (F : DGFunctor A B) (i) (Q : PointedBimodule B C (F.obj i) k) :
    PointedEquivalence (Q.restrict F (.id _) i k) (((toQuasiFunctor F).pointedAt i).comp Q) :=
  ⟨Q.bimodule.asRestriction F, Q.bimodule.asRestriction_h F _⟩

lemma CofiberBound.restrictLeft (F : DGFunctor A B) (i)
    (ff : (toQuasiFunctor F).FullyFaithful) (surj : Function.Surjective F.obj)
    {Q : PointedBimodule B C (F.obj i) k}
    (p : Q.CofiberBound n) :
    (Q.restrict F (.id _) i k).CofiberBound n := by
  have hp : ((toQuasiFunctor F).pointedAt i).CofiberBound n :=
    cofiberBound_corepresentable (ff.corep i)
  have h : (toQuasiFunctor F).bimodule.ShiftsBound 0 := by
    apply Bimodule.shiftsBound_representsColumn
    intro j
    obtain ⟨i, rfl⟩ := surj j
    exact ⟨i, _, ff.corep _⟩
  exact (hp.comp_of_relativeBound h p).equiv (asRestriction F i Q).symm

lemma CofiberBound.restriction (F : DGFunctor A B) (G : DGFunctor A' C) (i i')
    (ff : (toQuasiFunctor F).FullyFaithful) (surj : Function.Surjective F.obj)
    {Q : PointedBimodule B C (F.obj i) (G.obj i')}
    (p : Q.CofiberBound n) :
    (Q.restrict F G i i').CofiberBound n := by
  let V := Q.restrict (.id _) G (F.obj i) i'
  have v : V.CofiberBound n := p
  exact v.restrictLeft F i ff surj

end PointedBimodule

lemma toQuasiFunctor_fullyFaithful (F : DGFunctor A B) (q : ∀ i i', (F.map i i').QuasiIso) :
    (toQuasiFunctor F).FullyFaithful := by
  intro i i'
  rw [funext (toQuasiFunctor_cohomology F i i')]
  exact mapH_bijective _ (q i i')

end price

open DGCat DGCat.TensorUnit

private lemma pair_rightUnit {X Y Z : Cochain} (p : Pairing X Y Z) (x y) :
    (rightUnitorIso Z).hom ((Tensor.pair p mul).e x y) =
      p.e ((rightUnitorIso X).hom x) ((rightUnitorIso Y).hom y) := by
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod a x =>
    induction y using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod b y =>
      rw [tensorPair_of_degree_zero_left _ _ _ (mem_degree_zero x), rightUnitor_hom,
          rightUnitor_hom, rightUnitor_hom]
      change ((x : ℂ) * y) • _ = _
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

abbrev IndexedCategory.rightUnitor (A : IndexedCategory I) :
    Morita.DGFunctor (A ⊠ scalarAlgebra) A :=
  DGFunctor.rightUnitor A.toCategory

def Bimodule.removeUnitRight (P : Morita.Bimodule A B) :
    BimoduleMap (P.tensor scalarAlgebra.diagonal) (P.res A.rightUnitor B.rightUnitor) where
  underlying := {
    f := fun j i => (rightUnitorIso (P.c i.1 j.1)).hom
    left_natural := fun _ _ _ => pair_rightUnit (P.pairLeft ..)
    right_natural := fun _ _ _ => pair_rightUnit (P.pairRight ..) }

lemma Bimodule.removeUnitRight_h (P : Morita.Bimodule A B) (x : P.cohomology i j) :
    P.removeUnitRight.mapCohomology (i := (i, ())) (j := (j, ()))
      (crossProduct x (scalarAlgebra.one ())) = x := by
  obtain ⟨x, _, rfl⟩ := (P.c i j).surj x
  exact Cochain.cl_congr _ ((rightUnitor_hom (P.c i j) x (1 : ℂ)).trans (one_smul ℂ x))

def PointedBimodule.rightUnitor (P : PointedBimodule A B i j) :
    PointedEquivalence (P.externalTensor (scalarAlgebra.identity.pointedAt ()))
      (P.restrict A.rightUnitor B.rightUnitor (i, ()) (j, ())) where
  map := P.bimodule.removeUnitRight.toDerivedIso fun i j => (rightUnitorIso (P.bimodule.c i.1 j.1)).quasiIso
  map_point := by erw [BimoduleMap.toDerivedIso_h]; exact P.bimodule.removeUnitRight_h P.point

lemma PointedBimodule.CofiberBound.tensorScalarRight {P : PointedBimodule A B i j} {n : ℤ}
    (p : P.CofiberBound n) :
    (P.externalTensor (scalarAlgebra.identity.pointedAt ())).CofiberBound n :=
  (p.restriction A.rightUnitor B.rightUnitor (i, ()) (j, ())
    (toQuasiFunctor_fullyFaithful _ fun _ _ => (rightUnitorIso _).quasiIso)
    (fun i => ⟨(i, ()), rfl⟩)).equiv P.rightUnitor.symm

/-- Tensor with an identity (right factor). -/
lemma PointedBimodule.CofiberBound.tensorIdRight {P : PointedBimodule A B i j} {n : ℤ}
    (p : P.CofiberBound n)
    (C : IndexedCategory K) (k : K) :
    (P.externalTensor (C.identity.pointedAt k)).CofiberBound n := by
  let W : PointedBimodule C scalarAlgebra k () :=
    (C.identity.pointedAt k).restrict (.id _) (C.scalar k) k ()
  have corep (i : I) :
      Bimodule.RepresentsColumn ((A.identity.pointedAt i).externalTensor W).point :=
    ⟨((A.identity.pointedAt i).externalTensor W).point_degree, fun a =>
      show Function.Bijective (fun x : (A ⊠ C).cohomHom (i, k) a =>
        x ⋄ (A ⊠ C).one _) by
        simp only [cohomComp_id]
        exact Function.bijective_id⟩

  have rel : ((A.identity.pointedAt i).externalTensor W).bimodule.ShiftsBound 0 :=
    Bimodule.shiftsBound_representsColumn _ fun a => ⟨_, _, corep a.1⟩
  show (P.externalTensor W).CofiberBound n
  exact ((PointedBimodule.cofiberBound_corepresentable (corep i)).comp_of_relativeBound rel
      p.tensorScalarRight).equiv
    ((PointedBimodule.CompositionEquivalence.left P).tensor (PointedBimodule.CompositionEquivalence.right W)).toEquivalence

private lemma pair_leftUnit {X Y Z : Cochain} (p : Pairing X Y Z) (x y) :
    (leftUnitorIso Z).hom ((Tensor.pair mul p).e x y) =
      p.e ((leftUnitorIso X).hom x) ((leftUnitorIso Y).hom y) := by
  induction x using Tensor.induction with
  | _zero => simp
  | _add => simp [*]
  | _prod x a =>
    induction y using Tensor.induction with
    | _zero => simp
    | _add => simp [*]
    | _prod y b =>
      rw [tensorPair_of_degree_zero_right _ _ _ _ (mem_degree_zero y), leftUnitor_hom,
          leftUnitor_hom, leftUnitor_hom]
      change ((x : ℂ) * y) • _ = _
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

abbrev IndexedCategory.leftUnitor (A : IndexedCategory I) :
    Morita.DGFunctor (scalarAlgebra ⊠ A) A :=
  DGFunctor.leftUnitor A.toCategory

def Bimodule.removeUnitLeft (P : Morita.Bimodule A B) :
    BimoduleMap (scalarAlgebra.diagonal.tensor P) (P.res A.leftUnitor B.leftUnitor) where
  underlying := {
    f := fun j i => (leftUnitorIso (P.c i.2 j.2)).hom
    left_natural := fun _ _ _ => pair_leftUnit (P.pairLeft ..)
    right_natural := fun _ _ _ => pair_leftUnit (P.pairRight ..) }

lemma Bimodule.removeUnitLeft_h (P : Morita.Bimodule A B) (x : P.cohomology i j) :
    P.removeUnitLeft.mapCohomology (i := ((), i)) (j := ((), j))
      (crossProduct (scalarAlgebra.one ()) x) = x := by
  obtain ⟨x, _, rfl⟩ := (P.c i j).surj x
  exact Cochain.cl_congr _ ((leftUnitor_hom (P.c i j) (1 : ℂ) x).trans (one_smul ℂ x))

def PointedBimodule.leftUnitor (P : PointedBimodule A B i j) :
    PointedEquivalence ((scalarAlgebra.identity.pointedAt ()).externalTensor P)
      (P.restrict A.leftUnitor B.leftUnitor ((), i) ((), j)) where
  map := P.bimodule.removeUnitLeft.toDerivedIso fun i j => (leftUnitorIso (P.bimodule.c i.2 j.2)).quasiIso
  map_point := by erw [BimoduleMap.toDerivedIso_h]; exact P.bimodule.removeUnitLeft_h P.point

lemma PointedBimodule.CofiberBound.tensorScalarLeft {P : PointedBimodule A B i j} {n : ℤ}
    (p : P.CofiberBound n) :
    ((scalarAlgebra.identity.pointedAt ()).externalTensor P).CofiberBound n :=
  (p.restriction A.leftUnitor B.leftUnitor ((), i) ((), j)
    (toQuasiFunctor_fullyFaithful _ fun _ _ => (leftUnitorIso _).quasiIso)
    (fun i => ⟨((), i), rfl⟩)).equiv P.leftUnitor.symm

/-- Tensor with an identity (left factor). -/
lemma PointedBimodule.CofiberBound.tensorIdLeft {P : PointedBimodule A B i j} {n : ℤ}
    (p : P.CofiberBound n)
    (C : IndexedCategory K) (k : K) :
    ((C.identity.pointedAt k).externalTensor P).CofiberBound n := by
  let W : PointedBimodule C scalarAlgebra k () :=
    (C.identity.pointedAt k).restrict (.id _) (C.scalar k) k ()
  have corep (i : I) :
      Bimodule.RepresentsColumn (W.externalTensor (A.identity.pointedAt i)).point :=
    ⟨(W.externalTensor (A.identity.pointedAt i)).point_degree, fun a =>
      show Function.Bijective (fun x : (C ⊠ A).cohomHom (k, i) a =>
        x ⋄ (C ⊠ A).one _) by
        simp only [cohomComp_id]
        exact Function.bijective_id⟩

  have rel : (W.externalTensor (A.identity.pointedAt i)).bimodule.ShiftsBound 0 :=
    Bimodule.shiftsBound_representsColumn _ fun a => ⟨_, _, corep a.2⟩
  show (W.externalTensor P).CofiberBound n
  exact ((PointedBimodule.cofiberBound_corepresentable (corep i)).comp_of_relativeBound rel
      p.tensorScalarLeft).equiv
    ((PointedBimodule.CompositionEquivalence.right W).tensor (PointedBimodule.CompositionEquivalence.left P)).toEquivalence

lemma PointedBimodule.CofiberBound.tensor {P : PointedBimodule A B i j}
    {Q : PointedBimodule A' B' i' j'} {n : ℤ}
    (p : P.CofiberBound n) (q : Q.CofiberBound n) (h : 0 ≤ n) :
    (P.externalTensor Q).CofiberBound n := by
  let V : PointedBimodule A scalarAlgebra i () := P.restrict (.id _) (B.scalar j) i ()
  have v : V.CofiberBound n := p
  have rel : (V.externalTensor (A'.identity.pointedAt i')).bimodule.ShiftsBound 0 := by
    intro M s low _ k
    rw [add_zero]
    exact (((v.tensorIdRight A' k.2).mono h).zero low).vanishesBelow (low ..)
  show (V.externalTensor Q).CofiberBound n
  exact ((v.tensorIdRight A' i').comp_of_relativeBound rel (q.tensorIdLeft scalarAlgebra ())).equiv
    ((PointedBimodule.CompositionEquivalence.right V).tensor (PointedBimodule.CompositionEquivalence.left Q)).toEquivalence

end

end OAI.CategoryTheory.BigradedDG.Morita

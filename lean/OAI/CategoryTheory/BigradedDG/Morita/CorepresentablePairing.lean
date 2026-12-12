import OAI.CategoryTheory.BigradedDG.Morita.BarUnits
import OAI.CategoryTheory.BigradedDG.Morita.Fractions
import OAI.CategoryTheory.DGCat.BimoduleHom

/-!
Pairing with a corepresentable bimodule realizes restriction on cohomology.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {f : I → J} {F : QuasiFunctor A B f}

/-! ## Marked columns -/

lemma IndexedCategory.diagonalUnit_bijective_right (P : Morita.Bimodule C A) (k i) :
    Bijective fun x : P.cohomology k i => x ⋈ A.diagonalUnit i := by
    rw [← funext (P.rightUnit_symm (i := k) (j := i))]
    exact P.rightUnit.symm.bijective k i

open DGCat

namespace Bimodule
variable {P : Morita.Bimodule A B} {i : I} {j : J} {t : P.cohomology i j}

/-- The chosen cycle induces a strict natural map from a representable to this column. -/
def colNT (g : Homogeneous 0 t) :
    (A.diagonal.underlying.left i).Morphism (P.underlying.left j) where
  hom a := HomComplex.fixRightCycle (P.pairLeft i a j) g.representative.degree g.representative.closed
  naturality _ _ _ _ := (P.underlying.assocLeft ..).symm

lemma colNT_h (g : Homogeneous 0 t) (a) (x : A.cohomHom i a) :
    mapH ((colNT g).hom a) x = x ▷ t := by
  obtain ⟨_, _, rfl⟩ := (A.homComplex ..).surj x
  conv_rhs => rw [← g.representative.class_eq]
  rfl

structure RepresentsColumn (t : P.cohomology i j) : Prop where
  gr : Homogeneous 0 t
  bij (a : I) : Bijective fun x : A.cohomHom i a => x ▷ t

lemma RepresentsColumn.colNT_quasi (h : RepresentsColumn t) : (colNT h.gr).ObjectwiseQuasi := by
  intro a
  rw [quasi_iff_total, funext (colNT_h h.gr a)]
  exact h.bij a

lemma RepresentsColumn.barPairing_bij (h : RepresentsColumn t) (M : Morita.Bimodule C A) (k : K) :
    Bijective fun x : M.cohomology k i => x ⋈ t := by
  let v := colNT h.gr
  let r := M.underlying.right k
  let g : Hom ((M ⊚ A.diagonal).c k i) ((M ⊚ P).c k j) := (v.barMap r).onBar
  have e (x : M.cohomology k i) :
      mapH g (x ⋈ A.diagonalUnit i) = x ⋈ t := by
    have s : mapH (v.hom i) (A.diagonalUnit i) = t :=
      (colNT_h h.gr _ (A.one i)).trans (one_leftAction _)
    have u : mapH g (x ⋈ A.diagonalUnit i) =
        barPairing (Q := P) (show M.cohomology k i from mapH (M.c _ _).id x)
          (mapH (v.hom i) (A.diagonalUnit i)) :=
      (v.barMap r).map_pairing i x _
    rw [u, s, mapH_id]
    rfl
  rw [← funext e]
  exact (mapH_bijective g (v.quasi h.colNT_quasi r)).comp
    (IndexedCategory.diagonalUnit_bijective_right ..)

end Bimodule

lemma QuasiFunctor.FullyFaithful.corep (ff : F.FullyFaithful) (i) :
    Bimodule.RepresentsColumn (F.mark i) := by
  refine ⟨F.degree_mark _, fun a => ?_⟩
  rw [← funext (fun x : A.cohomHom i a => F.lift_mark x)]
  exact (F.universal ..).comp (ff _ _)

namespace RightAdjoint
variable (r : RightAdjoint F)

lemma generator_corepresentable (i) : Bimodule.RepresentsColumn (r.generator i) := by
  refine ⟨r.generator_gr _, fun j => ?_⟩
  apply (Bijective.of_comp_iff' (r.counit_bijective i j) _).mp
  have e (x : B.cohomHom (f i) j) :
      r.counit.cohomMap ((x ▷ r.generator i) ⋈ F.mark i) = x := by
    rw [←barPairing_leftAction, Zigzag.leftAction, generator_contract]
    exact cohomComp_id x
  rw [Function.comp_def, funext e]
  exact bijective_id

lemma enter_bij (P : Morita.Bimodule C B) (k i) :
    Bijective fun x : P.cohomology k (f i) => x ⋈ r.generator i :=
  (r.generator_corepresentable i).barPairing_bij P k

end RightAdjoint

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita.Bimodule

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

/-! ## Evaluations for strict dg functors -/

open Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

section
variable (P : Morita.Bimodule A C) (F : DGFunctor B C)

def returnBalancedPairing : BalancedPairing (P.resR F) (toQuasiFunctor F).bimodule P where
  pairing i j k := P.pairRight i (F.obj j) k
  balance _ _ _ _ _ _ _ := (P.underlying.assocRight ..).symm
  left _ _ _ _ _ _ _ := P.underlying.assoc' ..
  right _ _ _ _ _ _ _ := P.underlying.assocRight ..

def returnMap : BimoduleMap ((P.resR F) ⊚ (toQuasiFunctor F).bimodule) P :=
  (P.returnBalancedPairing F).barMap

lemma returnMap_barPairing {i j} (x : (P.resR F).cohomology i j) :
    (P.returnMap F).mapCohomology (x ⋈ (toQuasiFunctor F).mark j) = x :=
  ((P.returnBalancedPairing F).barPairing x _).trans (rightAction_one (P := P) x)

lemma returnMap_quasi (ff : (toQuasiFunctor F).FullyFaithful) (i j) :
    ((P.returnMap F).app i (F.obj j)).QuasiIso := by
  apply (quasi_iff_total _).mpr
  apply (Bijective.of_comp_iff _ ((ff.corep j).barPairing_bij (P.resR F) i)).mp
  change Bijective (fun x => (P.returnMap F).mapCohomology (x ⋈ (toQuasiFunctor F).mark j))
  rw [funext (P.returnMap_barPairing F (i := i) (j := j))]
  exact bijective_id

end

variable (P : Morita.Bimodule B C) (F : DGFunctor A B)

def restrictBalancedPairing : BalancedPairing (toQuasiFunctor F).bimodule P (P.resL F) where
  pairing i j k := P.pairLeft j (F.obj i) k
  balance _ _ _ _ _ _ _ := (P.underlying.assocLeft ..).symm
  left _ _ _ _ _ _ _ := (P.underlying.assocLeft ..).symm
  right _ _ _ _ _ _ _ := (P.underlying.assoc' ..).symm

def restrictMap : BimoduleMap ((toQuasiFunctor F).bimodule ⊚ P) (P.resL F) :=
  (P.restrictBalancedPairing F).barMap

lemma restrictMap_barPairing (i : I) {k} (x : P.cohomology (F.obj i) k) :
    (P.restrictMap F).mapCohomology ((toQuasiFunctor F).mark i ⋈ x) = x :=
  ((P.restrictBalancedPairing F).barPairing _ x).trans (one_leftAction x)

lemma restrictMap_quasi : (P.restrictMap F).QuasiIso := by
  intro i k
  apply (quasi_iff_total _).mpr
  apply (Bijective.of_comp_iff _ ((toQuasiFunctor F).barPairing_bij P i k)).mp
  change Bijective (fun x => (P.restrictMap F).mapCohomology ((toQuasiFunctor F).mark i ⋈ x))
  rw [funext (P.restrictMap_barPairing F i (k := k))]
  exact bijective_id

def asRestriction : DerivedEquivalence (P.resL F) ((toQuasiFunctor F).bimodule ⊚ P) :=
  .backward (P.restrictMap F) (P.restrictMap_quasi F)

lemma asRestriction_h {i k} (x : (P.resL F).cohomology i k) :
    (P.asRestriction F).cohomMap x =
      (toQuasiFunctor F).mark i ⋈ (show P.cohomology (F.obj i) k from x) := by
  apply ((P.restrictMap F).bij (P.restrictMap_quasi F) i k).injective
  rw [asRestriction, Zigzag.backward_cohomMap, CohomologyMap.apply_inv, restrictMap_barPairing]

end

end OAI.CategoryTheory.BigradedDG.Morita.Bimodule

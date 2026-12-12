import OAI.CategoryTheory.BigradedDG.Morita.CorepresentablePairing
import OAI.CategoryTheory.BigradedDG.Morita.DerivedEvaluation
import OAI.CategoryTheory.DGCat.HomotopyProjectiveModules

/-!
Derived counits and unit pairings for adjoint kernels. Under the image hypothesis the extended
bimodule gives a localization.
-/

/-! ## Restriction and counit -/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

open Function DGCat DGCat.RightModuleHom

namespace Bimodule

/-- Bar resolution against the right action produces h-projective rows. -/
lemma row_hProjective (P : Morita.Bimodule A B) (i) :
    RightModuleHom.HProjective (A := B.toCategory) ((P ⊚ B.diagonal).underlying.right i) :=

  BarInduction.hProjective_inducedModule (DGFunctor.id B.toCategory) ⟨P.underlying.right i, P.unital.a i⟩

end Bimodule

namespace QuasiFunctor

variable {f : I → J} (F : QuasiFunctor A B f) (M : Morita.Bimodule C B)

/-- Precompose with the representable quasi-iso associated to the mark. -/
def preMark (i k) :
    Hom ((F.bimodule.rightHom M).c k i)
      (space (representable (A := B.toCategory) (f i)) (M.underlying.right k)) :=
  precomp (A := B.toCategory) (F.represent i) (M.underlying.right k)

/-- Then evaluate at the identity. -/
def markHom (i k) : Hom ((F.bimodule.rightHom M).c k i) (M.c k (f i)) :=
  (yonedaMap (A := B.toCategory) (a := f i) (M.underlying.right k)).comp (F.preMark M i k)

lemma markHom_quasi (i k) (hp : HProjective (A := B.toCategory) (F.bimodule.underlying.right i)) :
    (F.markHom M i k).QuasiIso := by
  unfold markHom
  apply CochainMap.quasiIso_comp
  ·

    exact quasi_precomp_of_hProjective (hProjective_representable (A := B.toCategory) (f i)) hp
      (F.represent i)
      (F.represent_quasi i)
  · exact (yonedaIso (A := B.toCategory) (M.underlying.right k) (f i) (M.unital.a k)).quasiIso

lemma markHom_apply (i k) (x : (F.bimodule.rightHom M).c k i) :
    F.markHom M i k x =
      (Evaluation.ev (F.bimodule.underlying.right i) (M.underlying.right k) (f i)).e x
        (F.degree_mark i).representative.val := by
  have h : (F.represent i).hom (f i) (B.id (f i)) = (F.degree_mark i).representative.val :=
    F.bimodule.unital.a i (f i) _
  rw [← h]
  exact evalAt_precomp (A := B.toCategory) (E := M.underlying.right k) (F.represent i) x (f i)
    (B.id (f i))

lemma eval_mark (i k) (x : (F.bimodule.rightHom M).cohomology k i) :
    (F.bimodule.evalRight M).mapCohomology (x ⋈ F.mark i) =
      mapH (F.markHom M i k) x := by
  obtain ⟨x, _, rfl⟩ := ((F.bimodule.rightHom M).c k i).surj x
  rw [← (F.degree_mark i).representative.class_eq]
  exact Cochain.cl_congr _ ((F.bimodule.evalRight_app M x _).trans (F.markHom_apply M i k x).symm)

lemma eval_bij (i k) (hp : HProjective (A := B.toCategory) (F.bimodule.underlying.right i)) :
    Bijective (fun x : (F.bimodule.rightHom M).cohomology k i =>
      (F.bimodule.evalRight M).mapCohomology (x ⋈ F.mark i)) := by
  simp only [eval_mark]
  exact mapH_bijective _ (F.markHom_quasi M i k hp)

def rightBar : QuasiFunctor A B f :=
  F.compose B.identity

/-- Restriction, computed as Hom over B out of F ⊚ B. -/
def resMat : Morita.Bimodule C A :=
  F.rightBar.bimodule.rightHom M

/-- First leg of evaluation, via augmentation of F ⊚ B backwards. -/
def counitResolve :
    DerivedEquivalence (F.resMat M ⊚ F.bimodule) (F.resMat M ⊚ F.rightBar.bimodule) :=
  F.bimodule.rightUnit.symm.prepend (F.resMat M)

/-- Second leg of evaluation. -/
def counitApply : BimoduleMap (F.resMat M ⊚ F.rightBar.bimodule) M :=
  F.rightBar.bimodule.evalRight M

/-- Evaluation roof. -/
def counit : DerivedMap (F.resMat M ⊚ F.bimodule) M :=
  (F.counitResolve M).toDerivedMap.trans (F.counitApply M).toZigzag

lemma counit_mark (i k) (x : (F.resMat M).cohomology k i) :
    (F.counit M).cohomMap (x ⋈ F.mark i) = (F.counitApply M).mapCohomology
      (x ⋈ F.rightBar.mark i) := by
  rw [counit, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, BimoduleMap.toZigzag_h]
  have h : (F.bimodule.rightUnit.symm.prepend (F.resMat M)).cohomMap (x ⋈ F.mark i) =
      x ⋈ (F.mark i ⋈ B.diagonalUnit (f i)) := by rw [Zigzag.prepend_barPairing, Bimodule.rightUnit_symm]
  exact congrArg (fun y => (F.counitApply M).mapCohomology y) h

lemma counit_bij (i k) :
    Bijective (fun x : (F.resMat M).cohomology k i => (F.counit M).cohomMap (x ⋈ F.mark i)) := by
  simp only [counit_mark]
  exact F.rightBar.eval_bij M i k (F.bimodule.row_hProjective i)

/-- The right adjoint in kernels. -/
def rightAdjointData : RightAdjoint F where
  bimodule := F.resMat B.diagonal
  counit := F.counit B.diagonal
  counit_bijective := F.counit_bij B.diagonal

end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

/-!
## Morita adjunction

Concrete construction of the unit and uniqueness of right adjoints.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {f : I → J} {F : QuasiFunctor A B f}

namespace QuasiFunctor
variable (F)

def restrictMap (P : Morita.Bimodule C B) :
    BimoduleMap (P ⊚ F.rightAdjointData.bimodule) (F.resMat P) :=
  F.rightBar.bimodule.dualComparison P

lemma restrictMap_counit {P : Morita.Bimodule C B} {k i} (x : P.cohomology k (f i)) :
    (F.counit P).cohomMap ((F.restrictMap P).mapCohomology (x ⋈ F.rightAdjointData.generator i) ⋈
        F.mark i) = x := by
  have h :
      (F.counit B.diagonal).cohomMap (F.rightAdjointData.generator i ⋈ F.mark i) =
        B.diagonalUnit (f i) :=
    F.rightAdjointData.generator_contract i
  exact (F.counit_mark ..).trans (((F.rightBar.bimodule.dualComparison_eval P x
          (F.rightAdjointData.generator i)
    (F.rightBar.mark i)).trans (congrArg (fun y : B.diagonal.cohomology .. => x ◁ y)
      ((F.counit_mark ..).symm.trans h))).trans (rightAction_one x))

lemma restrictMap_quasi (P : Morita.Bimodule C B) : (F.restrictMap P).QuasiIso := by
  apply BimoduleMap.quasiIso_of_bij
  intro k i
  apply (Bijective.of_comp_iff' (F.counit_bij P i k) _).mp
  apply (Bijective.of_comp_iff _ (F.rightAdjointData.enter_bij P k i)).mp
  simp only [Function.comp_def, F.restrictMap_counit]
  exact bijective_id

def adjUnitStep : BimoduleMap A.diagonal (F.resMat F.rightBar.bimodule) :=
  F.rightBar.bimodule.rightHomUnit

lemma adjUnitStep_point (i) :
    F.adjUnitStep.mapCohomology (A.diagonalUnit i) =
      (F.restrictMap _).mapCohomology (F.rightBar.mark i ⋈ F.rightAdjointData.generator i) := by
  apply (F.counit_bij F.rightBar.bimodule i i).injective
  dsimp only
  rw [restrictMap_counit, F.counit_mark]
  exact (F.rightBar.bimodule.rightHomUnit_eval _ _).trans (one_leftAction _)

def rightBarCollapse : DerivedEquivalence F.rightBar.bimodule F.bimodule :=
  F.bimodule.rightUnit

lemma rightBarCollapse_mark (i) :
    F.rightBarCollapse.cohomMap (F.rightBar.mark i) = F.mark i :=
  (F.bimodule.rightUnit_barPairing ..).trans (rightAction_one _)

def adjUnit : DerivedMap A.diagonal (F.bimodule ⊚ F.rightAdjointData.bimodule) :=
  F.adjUnitStep.toZigzag.trans <|
    .trans (.backward (F.restrictMap F.rightBar.bimodule) (F.restrictMap_quasi _))
      (F.rightBarCollapse.append F.rightAdjointData.bimodule).toDerivedMap

lemma adjUnit_point (i) :
    F.adjUnit.cohomMap (A.diagonalUnit i) = F.mark i ⋈ F.rightAdjointData.generator i := by
  rw [adjUnit, Zigzag.trans_cohomMap, BimoduleMap.toZigzag_h, adjUnitStep_point,
      Zigzag.trans_cohomMap,
    Zigzag.backward_cohomMap, CohomologyMap.inv_apply, Zigzag.toDerivedMap_cohomMap, Zigzag.append_barPairing, rightBarCollapse_mark]

end QuasiFunctor

attribute [local irreducible] QuasiFunctor.rightAdjointData

namespace RightAdjoint
variable (r : RightAdjoint F)

/-- Compare a right adjoint with the chosen one by its counit. -/
def compare : DerivedMap r.bimodule F.rightAdjointData.bimodule :=
  r.bimodule.rightUnit.symm.toDerivedMap.trans <|
    (F.adjUnit.prepend r.bimodule).trans <|
      (barAssociator ..).toDerivedMap.trans <|
        (r.counit.append _).trans F.rightAdjointData.bimodule.leftUnit.toDerivedMap

lemma compare_generator (i) :
    r.compare.cohomMap (r.generator i) = F.rightAdjointData.generator i := by
  rw [compare, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, Bimodule.rightUnit_symm,
      Zigzag.trans_cohomMap,
    Zigzag.prepend_barPairing, QuasiFunctor.adjUnit_point, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, barAssociator_pair,
    Zigzag.trans_cohomMap, Zigzag.append_barPairing, generator_contract, Zigzag.toDerivedMap_cohomMap, Bimodule.leftUnit_barPairing]
  exact one_leftAction _

lemma compare_bij (j i) : Bijective (r.compare.cohomMap (i := j) (j := i)) := by
  apply (Bijective.of_comp_iff _ ((r.generator_corepresentable i).bij j)).mp
  simp only [Function.comp_def, Zigzag.leftAction, r.compare_generator]
  exact (F.rightAdjointData.generator_corepresentable i).bij j

def comparisonIso : DerivedEquivalence r.bimodule F.rightAdjointData.bimodule :=
  r.compare.upgrade r.compare_bij

lemma comparisonIso_generator (i) :
    r.comparisonIso.cohomMap (r.generator i) = F.rightAdjointData.generator i := by
  rw [comparisonIso, Zigzag.upgrade_cohomMap, r.compare_generator]

def unit : DerivedMap A.diagonal (F.bimodule ⊚ r.bimodule) :=
  F.adjUnit.trans (r.comparisonIso.symm.prepend F.bimodule).toDerivedMap

lemma unit_point (i) : r.unit.cohomMap (A.diagonalUnit i) = F.mark i ⋈ r.generator i := by
  rw [unit, Zigzag.trans_cohomMap, QuasiFunctor.adjUnit_point, Zigzag.toDerivedMap_cohomMap,
      Zigzag.prepend_barPairing,
    ←r.comparisonIso_generator, Zigzag.symm_apply]

def insertUnitLeft (P : Morita.Bimodule A C) : DerivedMap P (F.bimodule ⊚ r.bimodule ⊚ P) :=
  P.leftUnit.symm.toDerivedMap.trans <|
    (r.unit.append P).trans (barAssociator ..).symm.toDerivedMap

lemma insertUnitLeft_h {P : Morita.Bimodule A C} {i k} (x : P.cohomology i k) :
    (r.insertUnitLeft P).cohomMap x = F.mark i ⋈ r.generator i ⋈ x := by
  rw [insertUnitLeft, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, Bimodule.leftUnit_symm,
      Zigzag.trans_cohomMap,
    Zigzag.append_barPairing, unit_point, Zigzag.toDerivedMap_cohomMap, barAssociator_symm_pair]

def insertUnitRight (P : Morita.Bimodule C A) : DerivedMap P ((P ⊚ F.bimodule) ⊚ r.bimodule) :=
  P.rightUnit.symm.toDerivedMap.trans <|
    (r.unit.prepend P).trans (barAssociator ..).toDerivedMap

lemma insertUnitRight_h {P : Morita.Bimodule C A} {k i} (x : P.cohomology k i) :
    (r.insertUnitRight P).cohomMap x = (x ⋈ F.mark i) ⋈ r.generator i := by
  rw [insertUnitRight, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, Bimodule.rightUnit_symm,
      Zigzag.trans_cohomMap,
    Zigzag.prepend_barPairing, unit_point, Zigzag.toDerivedMap_cohomMap, barAssociator_pair]

def applyCounitLeft (P : Morita.Bimodule B C) : DerivedMap (r.bimodule ⊚ F.bimodule ⊚ P) P :=
  (barAssociator ..).toDerivedMap.trans <|
    (r.counit.append P).trans P.leftUnit.toDerivedMap

lemma applyCounitLeft_h {P : Morita.Bimodule B C} {i k} (x : P.cohomology (f i) k) :
    (r.applyCounitLeft P).cohomMap (r.generator i ⋈ F.mark i ⋈ x) = x := by
  rw [applyCounitLeft, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, barAssociator_pair,
      Zigzag.trans_cohomMap,
    Zigzag.append_barPairing, generator_contract, Zigzag.toDerivedMap_cohomMap, Bimodule.leftUnit_barPairing]
  exact one_leftAction _

def applyCounitRight (P : Morita.Bimodule C B) : DerivedMap ((P ⊚ r.bimodule) ⊚ F.bimodule) P :=
  (barAssociator ..).symm.toDerivedMap.trans <|
    (r.counit.prepend P).trans P.rightUnit.toDerivedMap

lemma applyCounitRight_h {P : Morita.Bimodule C B} {k i} (x : P.cohomology k (f i)) :
    (r.applyCounitRight P).cohomMap ((x ⋈ r.generator i) ⋈ F.mark i) = x := by
  rw [applyCounitRight, Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap,
      barAssociator_symm_pair, Zigzag.trans_cohomMap,
    Zigzag.prepend_barPairing, generator_contract, Zigzag.toDerivedMap_cohomMap, Bimodule.rightUnit_barPairing]
  exact rightAction_one _

/-- Unit is invertible for a fully faithful arrow. -/
lemma unit_bij (ff : F.FullyFaithful) (i i') :
    Bijective (r.unit.cohomMap (i := i) (j := i')) := by
  have e (x : A.cohomHom i' i) :
      r.unit.cohomMap x = F.mark i ⋈ F.mapCohomology x ▷ r.generator i' := by
    have h : (show A.diagonal.cohomology i i' from x) = x ▷ A.diagonalUnit i' :=
      (cohomComp_id x).symm
    calc
      _ = r.unit.cohomMap (x ▷ A.diagonalUnit i') := congrArg r.unit.cohomMap h
      _ = _ := by rw [Zigzag.leftAction,r.unit_point,barPairing_leftAction,←F.lift_mark x,barPairing_balance]
  erw [funext e]
  exact (F.barPairing_bij ..).comp (((r.generator_corepresentable i').bij _).comp (ff i' i))

end RightAdjoint

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG
open Function

variable {I J K : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}
  {f : I → J} {F : QuasiFunctor A B f}

namespace RightAdjoint
variable (r : RightAdjoint F)

lemma enter_bij_left (ff : F.FullyFaithful) (P : Morita.Bimodule A C) (i k) :
    Bijective fun x : P.cohomology i k => r.generator i ⋈ x := by
  let u := r.unit.upgrade (r.unit_bij ff)
  apply (Bijective.of_comp_iff' (F.barPairing_bij (r.bimodule ⊚ P) i k) _).mp
  let d := (P.leftUnit.symm.trans (u.append P)).trans (barAssociator ..).symm
  have e (x : P.cohomology i k) : d.cohomMap x = F.mark i ⋈ r.generator i ⋈ x := by
    dsimp only [d, u]
    rw [Zigzag.trans_cohomMap, Zigzag.trans_cohomMap, Bimodule.leftUnit_symm,
        Zigzag.append_barPairing,
      Zigzag.upgrade_cohomMap, r.unit_point, barAssociator_symm_pair]
  rw [Function.comp_def, ←funext e]
  exact d.bijective i k

lemma applyCounitLeft_bij (ff : F.FullyFaithful) (P : Morita.Bimodule B C) (i k) :
    Bijective ((r.applyCounitLeft P).cohomMap (i := f i) (j := k)) := by
  apply (Bijective.of_comp_iff _
    ((r.enter_bij_left ff (F.bimodule ⊚ P) i k).comp (F.barPairing_bij P i k))).mp
  simp only [Function.comp_def, r.applyCounitLeft_h]
  exact bijective_id

end RightAdjoint

lemma Zigzag.prepend_bijective {e : Bool} {P Q : Morita.Bimodule B C}
    (z : Zigzag e P Q) (F : QuasiFunctor A B f)
    (i k) (b : Bijective (z.cohomMap (i := f i) (j := k))) :
    Bijective ((z.prepend F.bimodule).cohomMap (i := i) (j := k)) := by
  apply (Bijective.of_comp_iff _ (F.barPairing_bij P i k)).mp
  simp only [Function.comp_def, Zigzag.prepend_barPairing]
  exact (F.barPairing_bij Q i k).comp b

namespace QuasiFunctor
variable (F)

lemma bij_of_mark {e : Bool} (G : QuasiFunctor A B f) (z : Zigzag e F.bimodule G.bimodule)
    (mark : ∀ i, z.cohomMap (F.mark i) = G.mark i) (i j) :
    Bijective (z.cohomMap (i := i) (j := j)) := by
  apply (Bijective.of_comp_iff _ (F.universal i j)).mp
  simp only [Function.comp_def, z.rightAction, mark]
  exact G.universal i j

def pathOfMark (G : QuasiFunctor A B f) (z : DerivedMap F.bimodule G.bimodule)
    (mark : ∀ i, z.cohomMap (F.mark i) = G.mark i) :
    F.MarkedIso G where
  eqv := z.upgrade (F.bij_of_mark G z mark)
  mark := fun i => by rw [Zigzag.upgrade_cohomMap,mark]

variable (s : K → I)

abbrev part : QuasiFunctor (A.restrict s) (B.restrict (f ∘ s)) id :=
  F.sub s (f ∘ s) id

private def partMap :
    DerivedMap ((F.part s).bimodule ⊚ (B.inclusion (f ∘ s)).bimodule)
      ((A.inclusion s).bimodule ⊚ F.bimodule) :=
  ((F.bimodule.resL (A.inclusionFunctor s)).returnMap (B.inclusionFunctor (f ∘ s))).toZigzag.trans
    (F.bimodule.asRestriction (A.inclusionFunctor s)).toDerivedMap

def partPath :
    ((F.part s).compose (B.inclusion (f ∘ s))).MarkedIso ((A.inclusion s).compose F) :=
  pathOfMark _ _ (F.partMap s) (fun k => by
    unfold partMap
    erw [Zigzag.trans_cohomMap, BimoduleMap.toZigzag_h,
      Bimodule.returnMap_barPairing (x := (F.part s).mark k), Zigzag.toDerivedMap_cohomMap,
      Bimodule.asRestriction_h]
    rfl)

private def partSquare :
    DerivedEquivalence ((A.inclusion s).bimodule ⊚ F.bimodule) ((F.part s).bimodule ⊚
        (B.inclusion (f ∘ s)).bimodule) :=
  (F.partPath s).symm.eqv

variable {L : Type} {D : IndexedCategory L}

/-- Restrict at list after arrow, or list before part. Formula stated with inclusion-kernel on
first side, strict restriction on second. -/
def partLeft (P : Morita.Bimodule B D) :
    DerivedEquivalence ((A.inclusion s).bimodule ⊚ F.bimodule ⊚ P)
      ((F.part s).bimodule ⊚ P.resL (B.inclusionFunctor (f ∘ s))) :=
  (barAssociator ..).trans <|
    ((F.partSquare s).append P).trans <|
      (barAssociator ..).symm.trans
        ((P.asRestriction (B.inclusionFunctor (f ∘ s))).symm.prepend _)

lemma partLeft_h {P : Morita.Bimodule B D} {k l} (x : P.cohomology (f (s k)) l) :
    (F.partLeft s P).cohomMap ((A.inclusion s).mark k ⋈ F.mark (s k) ⋈ x) =
      (F.part s).mark k ⋈ (show (P.resL (B.inclusionFunctor (f ∘ s))).cohomology k l from x) := by
  have h : (F.partSquare s).cohomMap ((A.inclusion s).mark k ⋈ F.mark (s k)) =
      (F.part s).mark k ⋈ (B.inclusion (f ∘ s)).mark k :=
    (F.partPath s).symm.mark k
  have h' := P.asRestriction_h (B.inclusionFunctor (f ∘ s)) (i := k) (k := l) x
  let w := (F.part s).mark k
  let v := (B.inclusion (f ∘ s)).mark k
  let z :
      DerivedEquivalence ((B.inclusion (f ∘ s)).bimodule ⊚ P)
        (P.resL (B.inclusionFunctor (f ∘ s))) :=
    (P.asRestriction (B.inclusionFunctor (f ∘ s))).symm
  have hz : z.cohomMap (v ⋈ x) = x :=
    (congrArg z.cohomMap h'.symm).trans (Zigzag.symm_apply (P.asRestriction (B.inclusionFunctor (f ∘ s))) x)
  let a := (A.inclusion s).mark k
  let b := F.mark (s k)
  let next :=
    (barAssociator (F.part s).bimodule (B.inclusion (f ∘ s)).bimodule P).symm.trans (z.prepend _)
  let tail := ((F.partSquare s).append P).trans next
  refine (Zigzag.trans_cohomMap (barAssociator (A.inclusion s).bimodule F.bimodule P) tail
      (a ⋈ b ⋈ x)).trans ?_
  refine (congrArg tail.cohomMap (barAssociator_pair a b x)).trans ?_
  refine (Zigzag.trans_cohomMap ((F.partSquare s).append P) next ((a ⋈ b) ⋈ x)).trans ?_
  refine (congrArg next.cohomMap (((F.partSquare s).append_barPairing (a ⋈ b) x).trans
    (congrArg (fun t => t ⋈ x) h))).trans ?_
  refine (Zigzag.trans_cohomMap (barAssociator (F.part s).bimodule (B.inclusion (f ∘ s)).bimodule
        P).symm (z.prepend _) ((w ⋈ v) ⋈ x)).trans ?_
  exact (congrArg ((z.prepend _).cohomMap) (barAssociator_symm_pair w v x)).trans
    ((z.prepend_barPairing w (v ⋈ x)).trans (congrArg (barPairing w) hz))

end QuasiFunctor

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! Kernel mate of a lax square, given right adjoints, and coordinates on its target. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.Saturation

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J K L : Type}
  {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K} {D : IndexedCategory L}
  {t : I → K} {u : J → L}
  {T : QuasiFunctor A C t} {U : QuasiFunctor B D u}

section Mate

variable {P : Morita.Bimodule A B} {Q : Morita.Bimodule C D}

def mate (r : RightAdjoint T) (s : RightAdjoint U)
    (h : DerivedMap (P ⊚ U.bimodule) (T.bimodule ⊚ Q)) :
    DerivedMap (r.bimodule ⊚ P) (Q ⊚ s.bimodule) :=
  ((((s.insertUnitRight P).trans (h.append s.bimodule)).prepend r.bimodule).trans
    (barAssociator ..).toDerivedMap).trans ((r.applyCounitLeft Q).append s.bimodule)

lemma mate_enter (r : RightAdjoint T) (s : RightAdjoint U)
    (h : DerivedMap (P ⊚ U.bimodule) (T.bimodule ⊚ Q))
    {i j} (x : P.cohomology i j) (y : Q.cohomology (t i) (u j))
    (e : h.cohomMap (x ⋈ U.mark j) = T.mark i ⋈ y) :
    (mate r s h).cohomMap (r.generator i ⋈ x) = y ⋈ s.generator j := by
  rw [mate, Zigzag.trans_cohomMap, Zigzag.trans_cohomMap, Zigzag.prepend_barPairing,
      Zigzag.trans_cohomMap,
    s.insertUnitRight_h, Zigzag.append_barPairing, e, Zigzag.toDerivedMap_cohomMap, barAssociator_pair,
    Zigzag.append_barPairing, r.applyCounitLeft_h]

end Mate

variable {g : K → L} (G : QuasiFunctor C D g) (s : RightAdjoint U)
  {j j' : J} {k k' : K}

/-- Coordinates on target of mate when Q itself represents an arrow. -/
def tensorGenerator (x : D.cohomHom (u j) (g k)) : (G.bimodule ⊚ s.bimodule).cohomology k j :=
  G.mark k ⋈ (x ▷ s.generator j)

lemma tensorGenerator_bij (j k) : Function.Bijective (tensorGenerator G s (j := j) (k := k)) :=
  (G.barPairing_bij s.bimodule k j).comp ((s.generator_corepresentable j).bij (g k))

lemma tensorGenerator_zero (j k) : tensorGenerator G s (j := j) (k := k) 0 = 0 := by
  rw [tensorGenerator, map_zero, LinearMap.zero_apply, map_zero]

lemma tensorGenerator_left (a : C.cohomHom k k') (x : D.cohomHom (u j) (g k)) :
    tensorGenerator G s (G.mapCohomology a ⋄ x) = a ▷ tensorGenerator G s x := by
  rw [tensorGenerator, tensorGenerator, barPairing_leftAction, ← G.lift_mark, barPairing_balance,
      leftAction_assoc]

lemma tensorGenerator_right (x : D.cohomHom (u j) (g k)) (a : B.cohomHom j' j) :
    tensorGenerator G s (x ⋄ U.mapCohomology a) = tensorGenerator G s x ◁ a := by
  rw [tensorGenerator, tensorGenerator, leftAction_assoc, s.generator_turn, barPairing_rightAction,
      actions_commute]

end

end OAI.CategoryTheory.BigradedDG.Morita.Saturation

/-! ## Inverting denominators in a left module -/

namespace OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function

lemma localization_of_equiv {U V U' V' : Cochain} {D : Type} {S : Set D}
    {a : D → Cohomology U → Cohomology U} {b : D → Cohomology V → Cohomology V} {g : Cohomology U →
        Cohomology V}
    {a' : D → Cohomology U' → Cohomology U'} {b' : D → Cohomology V' → Cohomology V'}
      {g' : Cohomology U' → Cohomology V'}
    (h : FractionCriterion S a b g)
    (x : CohomologyMap U' U) (y : CohomologyMap V V')
    (bx : Bijective x) (by' : Bijective y)
    (l : ∀ s t, a s (x t) = x (a' s t))
    (r : ∀ s t, b' s (y t) = y (b s t))
    (eq : ∀ t, y (g (x t)) = g' t) : FractionCriterion S a' b' g' where
  action_bijective s hs := by
    apply (Bijective.of_comp_iff _ by').mp
    rw [Function.comp_def, funext (r s)]
    exact by'.comp (h.action_bijective s hs)
  kernel_torsion z e := by
    obtain ⟨s, hs, d⟩ := h.kernel_torsion (x z) (by apply by'.1; rw [eq, e, map_zero])
    exact ⟨s, hs, bx.1 (by rw [← l, d, map_zero])⟩
  clearsDenominators z := by
    obtain ⟨t,rfl⟩ := by'.2 z
    obtain ⟨s, hs, u, d⟩ := h.clearsDenominators t
    obtain ⟨v, rfl⟩ := bx.2 u
    exact ⟨s, hs, v, by rw [r, d, eq]⟩

variable {I J K D : Type} {A : IndexedCategory I} {B : IndexedCategory J} {C : IndexedCategory K}

def RetractDense (B : IndexedCategory J) (f : I → J) :=
  ∀ j, ∃ i, ∃ a : B.cohomHom j (f i), ∃ b : B.cohomHom (f i) j, b ⋄ a = B.one j

lemma RetractDense.bijective {f : I → J} (g : RetractDense B f)
    {P Q : Morita.Bimodule B C} (w : DerivedMap P Q)
    (h : ∀ i k, Bijective (w.cohomMap (i := f i) (j := k)))
    (j k) : Bijective (w.cohomMap (i := j) (j := k)) := by
  obtain ⟨i, a, b, e⟩ := g j
  constructor
  · intro x y t
    have v : a ▷ x = a ▷ y := (h i k).1 (by rw [w.leftAction, w.leftAction, t])
    have u : b ▷ a ▷ x = b ▷ a ▷ y := by rw [v]
    rwa [← leftAction_assoc, ← leftAction_assoc, e, one_leftAction, one_leftAction] at u
  · intro y
    obtain ⟨x, v⟩ := (h i k).2 (a ▷ y)
    exact ⟨b ▷ x, by rw [w.leftAction, v, ← leftAction_assoc, e, one_leftAction]⟩

structure BimoduleExtension (P : Morita.Bimodule A C) where
  target : Morita.Bimodule A C
  map : DerivedMap P target

namespace BimoduleExtension

def Localizes {P : Morita.Bimodule A C} (z : BimoduleExtension P)
    (S : Set D) {i} (d : D → A.cohomHom i i) :=
  ∀ k, FractionCriterion S (fun s x => d s ▷ x) (fun s x => d s ▷ x) (fun x :
      P.cohomology i k => z.map.cohomMap x)

def ofAdjunction (P : Morita.Bimodule A C) {f : I → J} {F : QuasiFunctor A B f}
    (r : RightAdjoint F) :
    BimoduleExtension P :=
  ⟨_, r.insertUnitLeft P⟩

lemma ofAdjunction_localizes (P : Morita.Bimodule A C) {A' : IndexedCategory I}
    {F : QuasiFunctor A A' id} (r : RightAdjoint F)
    {S : Set (EndFamily A)} (cov : BimoduleFractions S F)
    (i) : (ofAdjunction P r).Localizes S (fun s => (s i).val) := by
  intro k
  refine localization_of_equiv (cov.left P r i k) (CohomologyMap.id _) (F.pull _)
    Function.bijective_id (F.pull_bij ..) (fun _ _ => rfl) ?_ ?_
  · intro s x
    change (s i).val ▷ F.mark i ⋈ x = F.mark i ⋈ (F.mapCohomology (s i).val ▷ x)
    rw [barPairing_leftAction, ← barPairing_balance, F.lift_mark]
  · intro x
    exact (r.insertUnitLeft_h x).symm

variable {f : I → J} {F : QuasiFunctor A B f}
  (r : RightAdjoint F) (ff : F.FullyFaithful) (g : RetractDense B f)
  {P : Morita.Bimodule B C} (z : BimoduleExtension (F.bimodule ⊚ P))

private def counitEquiv (r : RightAdjoint F) (ff : F.FullyFaithful) (g : RetractDense B f)
    (P : Morita.Bimodule B C) : DerivedEquivalence (r.bimodule ⊚ F.bimodule ⊚ P) P :=
  (r.applyCounitLeft P).upgrade (g.bijective _ (r.applyCounitLeft_bij ff P))

def extend (r : RightAdjoint F) (ff : F.FullyFaithful) (g : RetractDense B f)
    (z : BimoduleExtension (F.bimodule ⊚ P)) : BimoduleExtension P where
  target := r.bimodule ⊚ z.target
  map := (counitEquiv r ff g P).symm.toDerivedMap.trans (z.map.prepend _)

lemma extend_onCohomology {i k} (x : P.cohomology (f i) k) :
    (extend r ff g z).map.cohomMap x =
      r.generator i ⋈ z.map.cohomMap (F.mark i ⋈ x) := by
  have e : (counitEquiv r ff g P).symm.cohomMap x = r.generator i ⋈ F.mark i ⋈ x := by
    apply ((counitEquiv r ff g P).bijective ..).1
    rw [Zigzag.apply_symm, counitEquiv, Zigzag.upgrade_cohomMap, r.applyCounitLeft_h]
  change ((counitEquiv r ff g P).symm.toDerivedMap.trans (z.map.prepend _)).cohomMap x =
    r.generator i ⋈ z.map.cohomMap (F.mark i ⋈ x)
  rw [Zigzag.trans_cohomMap, Zigzag.toDerivedMap_cohomMap, e, Zigzag.prepend_barPairing]

lemma extend_localizes {i} {S : Set D} {d : D → A.cohomHom i i} (h : z.Localizes S d) :
    (extend r ff g z).Localizes S (fun s => F.mapCohomology (d s)) := by
  intro k
  refine localization_of_equiv (h k) (F.pull P) (.atLeft (Bimodule.insertPair ..)
      (r.generator_gr i))
    (F.pull_bij ..) (r.enter_bij_left ff ..) ?_ ?_ ?_
  · intro s x
    rw [F.pull_eq, F.pull_eq, barPairing_leftAction, ← barPairing_balance, F.lift_mark]
  · intro s x
    change F.mapCohomology (d s) ▷ r.generator i ⋈ x = r.generator i ⋈ _
    rw [barPairing_leftAction, r.generator_turn, barPairing_balance]
  · exact fun x => (z.extend_onCohomology r ff g x).symm

lemma localizes_of_image {P : Morita.Bimodule A C} (z : BimoduleExtension P)
    {S : Set D} (d : D → EndFamily A) (i)
    (h : z.Localizes (d '' S) (fun s => (s i).val)) :
    z.Localizes S (fun s => (d s i).val) := by
  intro k
  exact
    { action_bijective := fun s hs => (h k).action_bijective _ ⟨s, hs, rfl⟩
      kernel_torsion := fun x hx => by
        obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := (h k).kernel_torsion x hx
        exact ⟨s, hs, e⟩
      clearsDenominators := fun y => by
        obtain ⟨_, ⟨s, hs, rfl⟩, e⟩ := (h k).clearsDenominators y
        exact ⟨s, hs, e⟩ }

end BimoduleExtension

end

end OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence

namespace OAI.CategoryTheory.BigradedDG

noncomputable section

open Morita
namespace BarCounit

variable {I J : Type} {A : Morita.IndexedCategory I} {B : Morita.IndexedCategory J} {f : I → J}

/-- Restriction computed by Hom out of resolved F. -/
def derivedCounit (F : Morita.QuasiFunctor A B f) (M : Morita.RightModule B) :
    Morita.ModuleCounit F M where
  restriction := F.resMat M
  extension := F.resMat M ⊚ F.rightBar.bimodule
  comparison := F.counitResolve M
  counit := F.counitApply M
  adjunct_bijective i := by
    have h := F.counit_bij M i ()
    simp only [Morita.QuasiFunctor.counit, Morita.Zigzag.trans_cohomMap,
        Morita.BimoduleMap.toZigzag_h, Morita.Zigzag.toDerivedMap_cohomMap] at h
    exact h

end BarCounit

theorem has_derived_counits : HasModuleCounits :=
  fun F M => ⟨BarCounit.derivedCounit F M⟩

end

end OAI.CategoryTheory.BigradedDG

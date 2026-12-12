import OAI.CategoryTheory.BigradedDG.KernelAdjunctions
import OAI.CategoryTheory.DG.MoritaBicategory

/-!
Exactness of a quasi-functor square is equivalent to invertibility of its mate under the given
adjunctions.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Bicategory DG DG.DerivedHom DG.MoritaObj.Coherence

variable {U X Y Z : Type} {A : IndexedCategory U} {B : IndexedCategory X} {C : IndexedCategory Y}
  {D : IndexedCategory Z}
variable {s : U → X} {t : U → Y} {i : X → Z} {j : Y → Z}
variable {S : QuasiFunctor A B s} {T : QuasiFunctor A C t} {I : QuasiFunctor B D i}
  {J : QuasiFunctor C D j}

lemma RightAdjoint.collect (n : RightAdjoint I) (P : Morita.Bimodule C D) {y x}
    (w : (P ⊚ n.bimodule).cohomology y x) :
    (n.applyCounitRight P).cohomMap (w ⋈ I.mark x) ⋈ n.generator x = w := by
  obtain ⟨v, rfl⟩ := (n.enter_bij P y x).surjective w
  rw [n.applyCounitRight_h]

lemma RightAdjoint.applyCounitRight_ho (n : RightAdjoint I) (P : Morita.Bimodule C D) :
    (n.applyCounitRight P).derivedHom =
      (α P n.bimodule I.bimodule).hom ≫ prepend P n.counit.derivedHom ≫ (r P).hom := by
  unfold RightAdjoint.applyCounitRight
  rw [Zigzag.trans_derivedHom, Zigzag.relax_derivedHom, Zigzag.trans_derivedHom,
      Zigzag.prepend_derivedHom, Zigzag.relax_derivedHom]
  rfl

namespace QuasiFunctorSquare

lemma leftUnit_cohomology (J : QuasiFunctor C D j) {y z}
    (w : (C.diagonal ⊚ J.bimodule).cohomology y z) :
    J.bimodule.leftUnit.cohomMap w = J.mark y ◁ unitEvaluation J y z w := by
  obtain ⟨v, rfl⟩ := ((C.identity.compose J).universal y z).surjective w
  have hv : unitEvaluation J y z ((C.identity.compose J).mark y ◁ v) = v :=
    ((C.identity.compose J).column y z).inv_apply _ v
  rw [hv]
  change J.bimodule.leftUnit.cohomMap ((C.diagonalUnit y ⋈ J.mark y) ◁ v) = _
  rw [barPairing_rightAction, Bimodule.leftUnit_barPairing]
  exact one_leftAction _

variable (k : QuasiFunctorSquare S T I J) (p : RightAdjoint T) (n : RightAdjoint I)

lemma comparison_derived :
    (k.comparison p).derivedHom =
      (α p.bimodule S.bimodule I.bimodule).hom ≫ prepend p.bimodule
        k.compositeEquivalence.derivedHom ≫
        (α p.bimodule T.bimodule J.bimodule).inv ≫ append p.counit.derivedHom J.bimodule := by
  unfold comparison
  simp only [Zigzag.toDerivedMap, Zigzag.relax_derivedHom, Zigzag.trans_derivedHom,
      Zigzag.append_derivedHom, Zigzag.prepend_derivedHom, Category.assoc]
  rfl

/-- Kernel equality in mate form. -/
lemma comparison_derived_eq
    (adj₁ : T.bimodule.morita ⊣ p.bimodule.morita)
    (adj₂ : I.bimodule.morita ⊣ n.bimodule.morita)
    (e₁ : counit adj₁ = p.counit.derivedHom)
    (e₂ : counit adj₂ = n.counit.derivedHom) :
    (k.comparison p).derivedHom ≫ J.bimodule.leftUnit.derivedHom =
      append (moritaMate adj₁ adj₂ k.compositeEquivalence.derivedHom) I.bimodule ≫
        (n.applyCounitRight J.bimodule).derivedHom := by
  have h := (moritaMate_iff adj₁ adj₂ k.compositeEquivalence.derivedHom _).mp rfl
  rw [e₁, e₂] at h
  rw [comparison_derived, Category.assoc, Category.assoc, Category.assoc,
      RightAdjoint.applyCounitRight_ho]
  exact h

variable (adj₁ : T.bimodule.morita ⊣ p.bimodule.morita)
  (adj₂ : I.bimodule.morita ⊣ n.bimodule.morita)
  (e₁ : counit adj₁ = p.counit.derivedHom)
  (e₂ : counit adj₂ = n.counit.derivedHom)
include e₁ e₂

lemma mate_cohomology {y x} (z : (p.bimodule ⊚ S.bimodule).cohomology y x) :
    fiberH (moritaMate adj₁ adj₂ k.compositeEquivalence.derivedHom) z =
      (J.mark y ◁ k.mateMap p z) ⋈ n.generator x := by
  have h := congrArg (fun f => fiberH f (z ⋈ I.mark x))
    (k.comparison_derived_eq p n adj₁ adj₂ e₁ e₂)
  rw [fiberH_comp, fiberH_comp, Zigzag.derivedHom_cohomology, Zigzag.derivedHom_cohomology,
      append_barPair,
    Zigzag.derivedHom_cohomology, leftUnit_cohomology] at h
  exact (n.collect J.bimodule _).symm.trans (congrArg (· ⋈ n.generator x) h.symm)

open Function (Bijective)

lemma mateMap_bijective_iff (x y) :
    Bijective (k.mateMap p (x := x) (y := y)) ↔
      Bijective (fiberH (i := y) (j := x) (moritaMate adj₁ adj₂
            k.compositeEquivalence.derivedHom)) := by
  rw [funext (k.mate_cohomology p n adj₁ adj₂ e₁ e₂ (x := x) (y := y))]
  exact (Bijective.of_comp_iff' ((n.enter_bij ..).comp (J.universal ..)) _).symm

end QuasiFunctorSquare

end

end OAI.CategoryTheory.BigradedDG.Morita

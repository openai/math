import OAI.CategoryTheory.BigradedDG.Morita.PointedInterchange
import OAI.CategoryTheory.DG.DerivedBimodule.MarkedClass

/-!
Restricting a marked class composes it with a graph and a cograph.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

variable {A B C A' B' C' : Morita.DGAlgebra}

abbrev cographPt (f : A ⟶ B) : Morita.PointedBimodule B A () () :=
  B.identity.pointedBimodule.restrict (.id _) f () ()

lemma adjointClass_ho (f : A ⟶ B) : adjointClass (ho f) = (cographPt f).toPointedAlgebraHom := by
  apply adjointClass_eq
  · refine ⟨_, rfl, (cographPt f).point_degree, ?_⟩
    rintro ⟨⟩
    change Function.Bijective fun x : B.cohomHom () () => (show B.cohomHom () () from x ⋄ B.one ())
    rw [funext (Morita.cohomComp_id (A := B) (i := ()) (j := ()))]
    exact Function.bijective_id
  · rw [graphClass_ho, ← MarkedClass.comp_eq, MarkedClass.unit, MarkedClass.le_iff]
    refine ⟨(B.diagonal.returnMap f).toZigzag, ?_⟩
    rw [Morita.BimoduleMap.toZigzag_h]
    exact B.diagonal.returnMap_barPairing f (cographPt f).point

lemma markedClass_resL (P : Morita.PointedBimodule A B () ()) (f : A' ⟶ A) :
    (P.restrict f (.id _) () ()).toPointedAlgebraHom = graphClass
      (ho f) ⋈ₘ P.toPointedAlgebraHom := by
  rw [graphClass_ho, ← MarkedClass.comp_eq]
  exact MarkedClass.eq_of (Morita.PointedBimodule.asRestriction f () P)

private lemma pull_id (P : Morita.PointedBimodule A B () ()) :
    P.restrict (.id _) (.id _) () () = P := rfl

lemma markedClass_resR (P : Morita.PointedBimodule A B () ()) (g : B' ⟶ B) :
    (P.restrict (.id _) g () ()).toPointedAlgebraHom = P.toPointedAlgebraHom ⋈ₘ adjointClass
      (ho g) := by
  let r := resComp (.id _) (.id _) g () () () P B.identity.pointedBimodule
    Function.bijective_id (fun _ _ => CochainMap.quasiIso_id _)
  let s :=
    (Morita.PointedBimodule.CompositionEquivalence.right P).toEquivalence.restrict (.id _) g () ()
  rw [adjointClass_ho, ← MarkedClass.comp_eq]
  have e := MarkedClass.eq_of (r.trans s).symm
  rw [pull_id] at e
  exact e

lemma markedClass_res (P : Morita.PointedBimodule A B () ()) (f : A' ⟶ A) (g : B' ⟶ B) :
    (P.restrict f g () ()).toPointedAlgebraHom = graphClass (ho f) ⋈ₘ P.toPointedAlgebraHom ⋈ₘ
      adjointClass (ho g) := by
  rewrite [← markedClass_resR, ← markedClass_resL]
  rfl

namespace MarkedClass

lemma tensor_eq (P : Morita.PointedBimodule A B () ()) (Q : Morita.PointedBimodule A' B' () ()) :
    MarkedClass.tensor P.toPointedAlgebraHom Q.toPointedAlgebraHom =
      (P.tensor Q).toPointedAlgebraHom :=
  eq_of ((eq_iff.mp P.toPointedAlgebraHom.rep_eq).some.tensor
      (eq_iff.mp Q.toPointedAlgebraHom.rep_eq).some)

lemma tensor_compose (x : MarkedClass A B) (y : MarkedClass B C) (x' : MarkedClass A' B')
    (y' : MarkedClass B' C') :
    MarkedClass.tensor x x' ⋈ₘ MarkedClass.tensor y y' = MarkedClass.tensor (x ⋈ₘ y)
      (x' ⋈ₘ y') := by
  rw [← x.rep_eq, ← y.rep_eq, ← x'.rep_eq, ← y'.rep_eq,
    ← comp_eq x.rep, ← comp_eq x'.rep, tensor_eq, tensor_eq, tensor_eq, ← comp_eq]
  exact eq_of (exchangeProd ..)

lemma tensor_unit (A A' : Morita.DGAlgebra) :
    MarkedClass.tensor (unit A) (unit A') = unit (A ▪ A') := by
  rw [unit, unit, tensor_eq]
  apply congrArg Morita.PointedBimodule.toPointedAlgebraHom
  rfl

lemma tensor_mono {x y : MarkedClass A B} {x' y' : MarkedClass A' B'}
    (h : x ≤ y) (h' : x' ≤ y') : MarkedClass.tensor x x' ≤ MarkedClass.tensor y y' := by
  rw [← x.rep_eq, ← y.rep_eq, ← x'.rep_eq, ← y'.rep_eq, tensor_eq, tensor_eq, le_iff]
  rcases h with ⟨p⟩
  rcases h' with ⟨q⟩
  exact ⟨p.tensor q⟩

end MarkedClass

variable {D D' : Morita.DGAlgebra}
open MonoidalCategory

def prodRestrictMap (P : Morita.PointedBimodule A B () ()) (Q : Morita.PointedBimodule A' B' () ())
    (f : C ⟶ A) (g : D ⟶ B) (f' : C' ⟶ A') (g' : D' ⟶ B') :
    Morita.BimoduleMap ((P.restrict f g () ()).tensor (Q.restrict f' g' () ())).bimodule
       ((P.tensor Q).restrict (f ⊗ₘ f') (g ⊗ₘ g') () ()).bimodule :=
  ((BimoduleMapOver.res P.bimodule f g).externalTensor (BimoduleMapOver.res Q.bimodule f'
        g')).toBimoduleHom.res
    (prodInclusion C C') (prodInclusion D D')

lemma prodRestrictMap_quasi (P : Morita.PointedBimodule A B () ())
    (Q : Morita.PointedBimodule A' B' () ())
    (f : C ⟶ A) (g : D ⟶ B) (f' : C' ⟶ A') (g' : D' ⟶ B') :
    (prodRestrictMap P Q f g f' g').QuasiIso :=
  fun _ _ => Tensor.quasi (P.bimodule.c () ()).id (Q.bimodule.c () ()).id (CochainMap.quasiIso_id _)
    (CochainMap.quasiIso_id _)

private lemma class_pair_id {X Y : Cochain} (x : Morita.Cohomology X) (y : Morita.Cohomology Y) :
    Morita.CohomologyMap.ofMap (Tensor.map X.id Y.id) (Morita.crossProduct x y) =
      Morita.crossProduct x y := by
  rw [Tensor.id]
  change mapH _ _ = _
  rw [mapH_id]
  rfl

lemma markedClass_prod_res (P : Morita.PointedBimodule A B () ())
    (Q : Morita.PointedBimodule A' B' () ())
    (f : C ⟶ A) (g : D ⟶ B) (f' : C' ⟶ A') (g' : D' ⟶ B') :
    MarkedClass.tensor (P.restrict f g () ()).toPointedAlgebraHom
      (Q.restrict f' g' () ()).toPointedAlgebraHom =
      graphClass (ho (f ⊗ₘ f')) ⋈ₘ MarkedClass.tensor P.toPointedAlgebraHom Q.toPointedAlgebraHom ⋈ₘ
        adjointClass (ho (g ⊗ₘ g')) := by
  rw [MarkedClass.tensor_eq, MarkedClass.tensor_eq, ← markedClass_res]
  apply MarkedClass.eq_of
  refine ⟨(prodRestrictMap ..).toDerivedIso (prodRestrictMap_quasi P Q f g f' g'), ?_⟩
  rw [Morita.BimoduleMap.toDerivedIso_h]
  exact class_pair_id P.point Q.point

lemma markedClass_tensor_restrictedDiag (f : C ⟶ A) (g : D ⟶ A) (f' : C' ⟶ A') (g' : D' ⟶ A') :
    MarkedClass.tensor (graphClass (ho f) ⋈ₘ adjointClass (ho g))
      (graphClass (ho f') ⋈ₘ adjointClass (ho g')) =
      graphClass (ho (f ⊗ₘ f')) ⋈ₘ adjointClass (ho (g ⊗ₘ g')) := by
  have e := markedClass_prod_res A.identity.pointedBimodule A'.identity.pointedBimodule f g f' g'
  rw [markedClass_res, markedClass_res, ← MarkedClass.unit, ← MarkedClass.unit,
      MarkedClass.tensor_unit,
    MarkedClass.unit_compose, MarkedClass.unit_compose] at e
  exact e.trans (congrArg (fun t => graphClass (ho (f ⊗ₘ f')) ⋈ₘ t) (MarkedClass.unit_compose _))

lemma box_graphClass_ho (f : A ⟶ B) (f' : A' ⟶ B') :
    MarkedClass.tensor (graphClass (ho f)) (graphClass (ho f')) = graphClass (ho (f ⊗ₘ f')) := by
  simpa only [id_tensorHom_id, ho_id, adjointClass_id, MarkedClass.compose_unit] using
    markedClass_tensor_restrictedDiag f (𝟙 B) f' (𝟙 B')

lemma box_adjointClass_ho (f : A ⟶ B) (f' : A' ⟶ B') :
    MarkedClass.tensor (adjointClass (ho f)) (adjointClass (ho f')) = adjointClass
      (ho (f ⊗ₘ f')) := by
  simpa only [id_tensorHom_id, ho_id, graphClass_id, MarkedClass.unit_compose] using
    markedClass_tensor_restrictedDiag (𝟙 B) f (𝟙 B') f'

end

end OAI.CategoryTheory.DG.DerivedBimodule

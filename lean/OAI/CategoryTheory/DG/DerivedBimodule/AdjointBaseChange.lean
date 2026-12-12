import OAI.CategoryTheory.DG.DerivedBimodule.DerivedSquares
import OAI.CategoryTheory.DG.DerivedBimodule.Restriction

/-!
A derived base change square identifies composites of graph classes and their adjoints.
-/

/-! ## `DerivedBaseChange` in `Morita.PointedEquivalence` classes of pointed matrices -/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory Category
open OAI.Algebra.BigradedComplex BigradedDG

attribute [local irreducible] Morita.BalancedPairing.barMap Morita.Bimodule.comp MarkedClass.compose

variable {A B C D : Morita.DGAlgebra}
variable {s : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {t : C ⟶ D}

abbrev graphModulePt (s : A ⟶ B) := (Morita.toQuasiFunctor s).pointedBimodule

abbrev restrictedDiagPt (t : C ⟶ D) (i : B ⟶ D) : Morita.PointedBimodule C B () () :=
  D.identity.pointedBimodule.restrict t i () ()

lemma restrictedDiag_markedClass (t : C ⟶ D) (i : B ⟶ D) :
    (restrictedDiagPt t i).toPointedAlgebraHom = graphClass (ho t) ⋈ₘ adjointClass (ho i) := by
  unfold restrictedDiagPt
  rw [markedClass_res, ← MarkedClass.unit, MarkedClass.unit_compose]

lemma augmentation_markedClass (P : Morita.PointedBimodule A B () ())
    (Q : Morita.PointedBimodule B C () ()) (R : Morita.PointedBimodule A C () ())
    (d : Morita.BalancedPairing P.bimodule Q.bimodule R.bimodule)
    (h : (d.pairing () () ()).H.e P.point Q.point = R.point) (w : d.barMap.QuasiIso) :
    P.toPointedAlgebraHom ⋈ₘ Q.toPointedAlgebraHom = R.toPointedAlgebraHom := by
  rw [← MarkedClass.comp_eq]
  apply MarkedClass.eq_of
  exact ⟨d.barMap.toDerivedIso w, (Morita.BimoduleMap.toDerivedIso_h d.barMap w _).trans
      ((d.barPairing P.point Q.point).trans h)⟩

lemma bar_marks (e : s ≫ i = g ≫ t) :
    ((barAugmentation e).pairing () () ()).H.e (cographPt g).point (graphModulePt s).point =
      (restrictedDiagPt t i).point := by
  have h : ((barAugmentation e).pairing () () ()).e (C.id ()) (B.id ()) = D.id () := by
    change (mu D).e (Morita.DGAlgebra.chainMap t _) (Morita.DGAlgebra.chainMap i _) = _
    rw [on_one, on_one]
    exact D.comp_id () () _
  change ((barAugmentation e).pairing () () ()).H.e
    (((cograph g).c () ()).cl _ (C.id_closed ())) (((graphModule s).c () ()).cl _ (B.id_closed ())) =
    D.complex.cl _ (D.id_closed ())
  rw [Pairing.H_cl]
  exact Cochain.cl_congr _ h

lemma TwoSidedBaseChange.markedClass {e : s ≫ i = g ≫ t} (h : TwoSidedBaseChange e) :
    adjointClass (ho g) ⋈ₘ graphClass (ho s) = graphClass (ho t) ⋈ₘ adjointClass (ho i) := by
  rw [adjointClass_ho, graphClass_ho, ← restrictedDiag_markedClass]
  exact augmentation_markedClass (cographPt g) (graphModulePt s) _ (barAugmentation e)
    (bar_marks e) h.1

variable {f : DerivedHom A B} {f' : DerivedHom C D}

lemma ArrowIso.graphClass (e : ArrowIso f f') :
    graphClass f ⋈ₘ graphClass e.right.hom =
      graphClass e.left.hom ⋈ₘ graphClass f' := by
  rw [← graphClass_comp, e.comm, graphClass_comp]

lemma ArrowIso.adjointClass_naturality (e : ArrowIso f f') :
    adjointClass f ⋈ₘ DerivedBimodule.graphClass e.left.hom =
      DerivedBimodule.graphClass e.right.hom ⋈ₘ adjointClass f' := by
  have a : f' ≫ e.right.inv = e.left.inv ≫ f := e.symm.comm
  have h := congrArg adjointClass a
  rw [adjointClass_comp, adjointClass_comp, iso_adjointClass e.right.inv,
    iso_adjointClass e.left.inv] at h
  simpa using h.symm

lemma MarkedClass.right_cancel {x y : MarkedClass A B} (e : DerivedHom B C) [IsIso e]
    (h : x ⋈ₘ graphClass e = y ⋈ₘ graphClass e) : x = y := by
  have k := congrArg (· ⋈ₘ adjointClass e) h
  simpa only [assoc, graph_adjoint_of_iso, compose_unit] using k

namespace DerivedBaseChange

variable [HasCofModel Morita.DGAlgebra]
variable {u : DerivedHom A C} {v : DerivedHom B D} {j : DerivedHom C D}

lemma markedClass (h : DerivedBaseChange f u v j) :
    adjointClass u ⋈ₘ graphClass f = graphClass j ⋈ₘ adjointClass v := by
  obtain ⟨_, _, k, h, ⟨q⟩⟩ := h.exists_strict
  have e := h.markedClass
  rw [← hoEval_ho k 0, ← hoEval_ho k 1] at e
  apply MarkedClass.right_cancel q.top.right.hom
  have a : adjointClass u ⋈ₘ graphClass q.top.left.hom =
      graphClass q.bot.left.hom ⋈ₘ adjointClass (hoEval 0 (ho k)) := q.leftSide.adjointClass_naturality
  have b : adjointClass v ⋈ₘ graphClass q.top.right.hom =
      graphClass q.bot.right.hom ⋈ₘ adjointClass (hoEval 1 (ho k)) := q.rightSide.adjointClass_naturality
  rw [MarkedClass.assoc, q.top.graphClass, ← MarkedClass.assoc, a, MarkedClass.assoc, e,
      MarkedClass.assoc, b, ← MarkedClass.assoc (graphClass j), q.bot.graphClass, MarkedClass.assoc]

variable {F : Morita.AlgebraMorphism A B} {G : Morita.AlgebraMorphism A C}
  {I : Morita.AlgebraMorphism B D} {J : Morita.AlgebraMorphism C D}

lemma exists_markedEquiv (h : DerivedBaseChange f u v j)
    (hf : Represents f F) (hg : Represents u G) (hi : Represents v I) (hj : Represents j J)
    (g : Morita.RightAdjoint G) (i : Morita.RightAdjoint I) :
    Nonempty (Morita.PointedEquivalence (g.pointedBimodule.comp F.pointedBimodule)
        (J.pointedBimodule.comp i.pointedBimodule)) := by
  rw [← MarkedClass.eq_iff, MarkedClass.comp_eq, MarkedClass.comp_eq,
      ← hf.graphClass, ← hg.adjointClass, ← hi.adjointClass, ← hj.graphClass]
  exact h.markedClass

omit [HasCofModel Morita.DGAlgebra] in
lemma adjoint_bijective {F : Morita.AlgebraMorphism A B} (r : Morita.RightAdjoint F) :
    Morita.UniversalPairingIso r.pointedBimodule :=
  fun M => (r.generator_corepresentable ()).barPairing_bij M ()

lemma adjoint_baseChange (h : DerivedBaseChange f u v j)
    (hf : Represents f F) (hg : Represents u G) (hi : Represents v I) (hj : Represents j J) :
    Morita.OneSidedBaseChange F G I J :=
  ⟨G.rightAdjointData, I.rightAdjointData, adjoint_bijective _, adjoint_bijective _,
      h.exists_markedEquiv hf hg hi hj _ _⟩

lemma quasiFunctor_square (h : DerivedBaseChange f u v j)
    (hf : Represents f F) (hg : Represents u G) (hi : Represents v I) (hj : Represents j J) :
    Morita.BaseChangeSquare F G I J where
  commutes := (hf.comp hi).path (by rw [h.comm]; exact hg.comp hj)
  horizontal := h.adjoint_baseChange hf hg hi hj
  vertical := h.flip.adjoint_baseChange hg hf hj hi

end DerivedBaseChange

end

end OAI.CategoryTheory.DG.DerivedBimodule

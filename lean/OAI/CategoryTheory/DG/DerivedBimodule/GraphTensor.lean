import OAI.CategoryTheory.BigradedDG.Morita.TensorMorphismClasses

/-!
Graph and adjoint classes of derived algebra maps commute with tensor products.
-/

namespace OAI.CategoryTheory.DG.DerivedBimodule

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.Algebra.BigradedComplex BigradedDG

open MonoidalCategory
variable {A B C A' B' C' : Morita.DGAlgebra}

/-- `tensor`, with output indices displayed by monoidal product. -/
def MarkedClass.tens (x : MarkedClass A B) (x' : MarkedClass A' B') :
    MarkedClass (A ⊗ A') (B ⊗ B') := x.tensor x'

lemma MarkedClass.tens_compose (x : MarkedClass A B) (y : MarkedClass B C)
    (x' : MarkedClass A' B') (y' : MarkedClass B' C') :
    x.tens x' ⋈ₘ y.tens y' = (x ⋈ₘ y).tens (x' ⋈ₘ y') :=
  MarkedClass.tensor_compose ..

private lemma tensor_graphClasses_ho (f : A ⟶ B) (g : A' ⟶ B') :
    graphClass (DerivedHom.tensor (ho f) (ho g)) = (graphClass (ho f)).tens (graphClass (ho g)) ∧
    adjointClass (DerivedHom.tensor (ho f) (ho g)) = (adjointClass (ho f)).tens
      (adjointClass (ho g)) := by
  rw [DerivedHom.tensor_ho]
  exact ⟨(box_graphClass_ho ..).symm, (box_adjointClass_ho ..).symm⟩

private lemma tensor_graphClasses (f : DerivedHom A B) (g : DerivedHom A' B') :
    graphClass (DerivedHom.tensor f g) = (graphClass f).tens (graphClass g) ∧
    adjointClass (DerivedHom.tensor f g) = (adjointClass f).tens (adjointClass g) := by
  induction f, g using DerivedHom.induct₂ with
  | arr => exact tensor_graphClasses_ho ..
  | @rev _ _ _ _ f g hf hg =>
    have := DerivedHom.tensor_isIso hf.isoHo.inv hg.isoHo.inv
    have e : inv (DerivedHom.tensor hf.isoHo.inv hg.isoHo.inv) =
        DerivedHom.tensor hf.isoHo.hom hg.isoHo.hom := by
      rw [← cancel_epi (DerivedHom.tensor hf.isoHo.inv hg.isoHo.inv), IsIso.hom_inv_id,
        ← DerivedHom.tensor_comp, hf.isoHo.inv_hom_id, hg.isoHo.inv_hom_id, DerivedHom.tensor_id]

    have e1 {A B : Morita.DGAlgebra} (d : DerivedHom A B) [IsIso d] :
        graphClass d = adjointClass (inv d) := by
      rw [iso_adjointClass, IsIso.inv_inv]
    constructor
    · rw [e1, e1, e1, e, IsIso.Iso.inv_inv, IsIso.Iso.inv_inv, WeakEq.isoHo_hom, WeakEq.isoHo_hom]
      exact (tensor_graphClasses_ho f g).2
    · rw [iso_adjointClass, iso_adjointClass, iso_adjointClass, e,
        IsIso.Iso.inv_inv, IsIso.Iso.inv_inv, WeakEq.isoHo_hom, WeakEq.isoHo_hom]
      exact (tensor_graphClasses_ho f g).1
  | comp _ _ _ _ ih jh =>
    rw [DerivedHom.tensor_comp, graphClass_comp, ih.1, jh.1, graphClass_comp, graphClass_comp,
        MarkedClass.tens_compose,
      adjointClass_comp, ih.2, jh.2, adjointClass_comp, adjointClass_comp, MarkedClass.tens_compose]
    exact ⟨rfl, rfl⟩

lemma graphClass_tensor (f : DerivedHom A B) (g : DerivedHom A' B') :
    graphClass (DerivedHom.tensor f g) = (graphClass f).tens (graphClass g) :=
  (tensor_graphClasses f g).1

lemma Represents.tensor {f : DerivedHom A B} {g : DerivedHom A' B'} {F : Morita.AlgebraMorphism A B}
    {G : Morita.AlgebraMorphism A' B'}
    (hf : Represents f F) (hg : Represents g G) :
    Represents (DerivedHom.tensor f g) (F.prod G) := by
  rw [represents_iff, graphClass_tensor, hf.graphClass, hg.graphClass]
  exact MarkedClass.tensor_eq F.pointedBimodule G.pointedBimodule

lemma quasiFunctorClass_tensor (f : DerivedHom A B) (g : DerivedHom A' B') :
    quasiFunctorClass (DerivedHom.tensor f g) = (quasiFunctorClass f).tensor
      (quasiFunctorClass g) := by
  apply Morita.AlgebraMorphismClass.pointedClass_injective
  rw [Morita.AlgebraMorphismClass.pointedClass_derived,
      Morita.AlgebraMorphismClass.pointedClass_tensor,
      Morita.AlgebraMorphismClass.pointedClass_derived,
      Morita.AlgebraMorphismClass.pointedClass_derived]
  exact graphClass_tensor f g

end

end OAI.CategoryTheory.DG.DerivedBimodule

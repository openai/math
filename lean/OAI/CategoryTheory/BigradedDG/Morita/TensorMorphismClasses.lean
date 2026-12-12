import OAI.CategoryTheory.DG.DerivedBimodule.Restriction

/-!
Tensor products of algebra morphism classes agree with the tensor products of their pointed
representatives.
-/

/-! Tensor product on `AlgebraMorphismClass`. -/

namespace OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

noncomputable section

set_option backward.isDefEq.respectTransparency false

open DG.DerivedBimodule
variable {A B C A' B' C' : DGAlgebra}

def pointedClass (f : AlgebraMorphismClass A B) : MarkedClass A B :=
  Quotient.lift (fun F => F.pointedBimodule.toPointedAlgebraHom)
    (by rintro _ _ ⟨p⟩; exact MarkedClass.eq_of (p.pointedBimodule ())) f

lemma pointedClass_ofMorphism (F : AlgebraMorphism A B) :
    F.algebraClass.pointedClass = F.pointedBimodule.toPointedAlgebraHom := rfl

lemma pointedClass_injective : Function.Injective (pointedClass (A := A) (B := B)) := by
  intro f g
  induction f using ind
  induction g using ind
  rw [pointedClass_ofMorphism, pointedClass_ofMorphism, MarkedClass.eq_iff, ofMorphism_eq]
  exact fun ⟨p⟩ => ⟨p.map, fun | () => p.map_point⟩

lemma pointedClass_comp (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C) :
    (f ≫ₜ g).pointedClass = f.pointedClass ⋈ₘ g.pointedClass := by
  induction f using ind
  induction g using ind
  rfl

lemma pointedClass_id (A : DGAlgebra) : (id A).pointedClass = MarkedClass.unit A := rfl

lemma pointedClass_ofFunctor (s : DGFunctor A B) :
    (ofFunctor s).pointedClass = (toQuasiFunctor s).pointedBimodule.toPointedAlgebraHom := rfl

lemma pointedClass_derived (f : DG.DerivedHom A B) :
    (quasiFunctorClass f).pointedClass = graphClass f := by
  rw [← ofMorphism_representative (quasiFunctorClass f), pointedClass_ofMorphism]
  rfl

def tensor (f : AlgebraMorphismClass A B) (f' : AlgebraMorphismClass A' B') :
    AlgebraMorphismClass (A ▪ A') (B ▪ B') :=
  (f.representative.prod f'.representative).algebraClass

lemma pointedClass_tensor (f : AlgebraMorphismClass A B) (f' : AlgebraMorphismClass A' B') :
    (f.tensor f').pointedClass = f.pointedClass.tensor f'.pointedClass := by
  have h :
      (f.representative.prod f'.representative).pointedBimodule.toPointedAlgebraHom =
        MarkedClass.tensor f.representative.algebraClass.pointedClass
        f'.representative.algebraClass.pointedClass :=
    (MarkedClass.tensor_eq f.representative.pointedBimodule f'.representative.pointedBimodule).symm
  rw [ofMorphism_representative, ofMorphism_representative] at h
  exact h

lemma ofMorphism_tensor (F : AlgebraMorphism A B) (G : AlgebraMorphism A' B') :
    (F.prod G).algebraClass = F.algebraClass.tensor G.algebraClass := by
  apply pointedClass_injective
  rw [pointedClass_tensor]
  exact (MarkedClass.tensor_eq F.pointedBimodule G.pointedBimodule).symm

lemma tensor_comp (f : AlgebraMorphismClass A B) (g : AlgebraMorphismClass B C)
    (f' : AlgebraMorphismClass A' B') (g' : AlgebraMorphismClass B' C') :
    (f ≫ₜ g).tensor (f' ≫ₜ g') = f.tensor f' ≫ₜ g.tensor g' := by
  apply pointedClass_injective
  simp only [pointedClass_tensor, pointedClass_comp, MarkedClass.tensor_compose]

lemma tensor_id (A A' : DGAlgebra) : (id A).tensor (id A') = id (A ▪ A') := by
  apply pointedClass_injective
  simp only [pointedClass_tensor, pointedClass_id, MarkedClass.tensor_unit]

open _root_.CategoryTheory MonoidalCategory DG in
lemma ofFunctor_tensor (s : A ⟶ B) (s' : A' ⟶ B') :
    ofFunctor (s ⊗ₘ s') = (ofFunctor s).tensor (ofFunctor s') := by
  apply pointedClass_injective
  rw [pointedClass_tensor, pointedClass_ofFunctor, pointedClass_ofFunctor, pointedClass_ofFunctor,
    ← graphClass_ho, ← graphClass_ho, ← graphClass_ho, box_graphClass_ho]

end

end OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

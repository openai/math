import OAI.CategoryTheory.DG.ConstantInsertion
import OAI.CategoryTheory.DG.UnaryAction

/-!
Componentwise unary substitutions commute with inserting a closed term at either end
of a two-variable context.
-/

namespace OAI

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open _root_.CategoryTheory Category

namespace CategoryTheory.DG.UnaryTerm
open SubstitutionSystem OAI.Geometry.Skein.SeamGrammar.Inset

universe u v
variable {C : Type u} [SubstitutionSystem.{v} C] {a a' b b' : C}

private lemma singletonMap_var (r : UnaryTerm a a') :
    r.apply (var ctx⟦a⟧ (0 : Fin 1)) =
      substitute (var ctx⟦a'⟧ (0 : Fin 1)) r.singletonMap := by
  have e := r.singletonMap_term (𝟙 _)
  rw [id_comp] at e
  rw [substitute_var]
  exact e.symm

private lemma singletonMap_constantTerm (r : UnaryTerm a a') (m : Term ctx⟦⟧ a)
    {x y : TermContext C} (f : x ⟶ y) :
    r.apply (weakenClosed x m) = substitute (weakenClosed y (r.apply m)) f := by
  rw [weakenClosed_substitute]
  exact (r.substitute_apply m _).symm

variable (p : ∀ i, UnaryTerm (ctx⟦a, b⟧.color i) (ctx⟦a', b'⟧.color i))

lemma prependConstant_componentwise (m : Term ctx⟦⟧ a) :
    prependConstant m b ≫ componentwise p =
      (p (1 : Fin 2)).singletonMap ≫ prependConstant ((p (0 : Fin 2)).apply m) b' := by
  apply TermContext.hom_ext
  intro i
  rw [term_componentwise]
  fin_cases i
  · exact (p (0 : Fin 2)).singletonMap_constantTerm m _
  · exact (p (1 : Fin 2)).singletonMap_var

lemma appendConstant_componentwise (n : Term ctx⟦⟧ b) :
    appendConstant a n ≫ componentwise p =
      (p (0 : Fin 2)).singletonMap ≫ appendConstant a' ((p (1 : Fin 2)).apply n) := by
  apply TermContext.hom_ext
  intro i
  rw [term_componentwise]
  fin_cases i
  · exact (p (0 : Fin 2)).singletonMap_var
  · exact (p (1 : Fin 2)).singletonMap_constantTerm n _

end CategoryTheory.DG.UnaryTerm

end

end OAI

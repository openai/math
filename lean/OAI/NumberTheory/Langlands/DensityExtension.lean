module

public import OAI.NumberTheory.Langlands.AF.SubquotDense
public import OAI.NumberTheory.Langlands.OfCategory

/-!
# Exact extension through a subquotient-dense functor

Compare DensityAT for extensions of natural transformations (in particular for uniqueness).
-/

public section

namespace OAI.NumberTheory.Langlands

universe u

/-- Theorem interface for extending homomorphisms. -/
class HasDenseExtensions : Prop where
  extend {C D E : Ac.{u}} [Abel D] [Abel E]
    {F : AF C D} {G : AF C E} (d : F.SubquotDense) (m : F.pp.Hom G.pp) :
    ∃ H : AF D E, H.Exact ∧ ∃ α : AI (F.seq H) G, ∀ {X} (p : Sb (F X)),
      (α.app X).hom.push (H.sub p) = m p

/-- Given an action on predicates, extend to an exact functor realizing this action. -/
theorem AF.SubquotDense.exists_extension [HasDenseExtensions.{u}]
    {C D E : Ac.{u}} [Abel D] [Abel E]
    {F : AF C D} {G : AF C E} (d : F.SubquotDense) (m : F.pp.Hom G.pp) :
    ∃ H : AF D E, H.Exact ∧ ∃ α : AI (F.seq H) G, ∀ {X} (p : Sb (F X)),
      (α.app X).hom.push (H.sub p) = m p :=
  HasDenseExtensions.extend d m

end OAI.NumberTheory.Langlands

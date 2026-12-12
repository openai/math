import OAI.CategoryTheory.BigradedDG.Morita.CompositionEquivalence
import OAI.CategoryTheory.BigradedDG.Morita.PolynomialLocalization

/-!
An exterior tensor product preserves the common nonnegative cofiber bound for two pointed bimodules.
-/

namespace OAI.CategoryTheory.BigradedDG

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex

theorem tensor_cofiber_bound : Morita.TensorCofiberBound := by
  intro A B C D P Q n h p q
  let f : Unit → Unit × Unit := fun _ => ((), ())
  exact (p.tensor q h).restriction ((A ⊠ B).inclusionFunctor f) ((C ⊠ D).inclusionFunctor f) () ()
    (Morita.toQuasiFunctor_fullyFaithful _ fun _ _ => CochainMap.quasiIso_id _)
    (fun _ => ⟨(), rfl⟩)

end

end OAI.CategoryTheory.BigradedDG

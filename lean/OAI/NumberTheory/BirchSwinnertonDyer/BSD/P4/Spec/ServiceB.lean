module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Service

/-!
# Geometric potentials

The machine potentials match our primary and marked formulas
even as total functions, not only on the intended domains.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec Abelian Ports _root_.CategoryTheory CategoryTheory Common Relative

variable (B : Basin)

lemma primary_at (Y : GS ℚ) [Y.IsSplitSemiAV] (b : Y.spec.Coeff) (S : Finset Nat.Primes) :
    pantry.primary (machine B) Y.spec b S =
      primary B Y (coeffEquiv Y b) S := by
  change _ = entryValues B Y (coeffEquiv Y b) S
  rw [Pantry.primary, entryValues, dite_eq_left (inferInstance : Y.IsSplitSemiAV)]
  by_cases hb : IsIdempotentElem b
  · rw [dite_eq_left ⟨pantry_valid _, hb⟩]
    by_cases e : Guarded S ∧ Entry S Y.primary
    · rw [dite_eq_left ⟨e.1, e.2, hb.map (coeffEquiv Y)⟩]
      exact machine_potential B _ _ S e.1 e.2
        (pantry.idempotent _ (pantry_valid Y) _ hb)
    · rw [Machine.potential, dite_eq_right (fun h => e ⟨h.1,h.2.1⟩),
        dite_eq_right (fun h => e ⟨h.1,h.2.1⟩)]
  · have hc : ¬ IsIdempotentElem (coeffEquiv Y b) := by
      intro h
      apply hb
      simpa using h.map (coeffEquiv Y).symm
    rw [dite_eq_right (fun h => hb h.2), dite_eq_right (fun h => hc h.2.2)]

lemma marked_at (A : AV ℚ) (b : A.spec.Coeff) (S : Finset Nat.Primes) :
    pantry.marked (machine B) A.spec A.spec_isAV b S =
      marked B A (coeffEquiv A.toGS b) S := by
  refine (primary_at B A.G (pantry.lift A.spec A.spec_isAV b) S).trans ?_
  rw [lift_eq]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

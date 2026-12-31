module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cap.Basic

/-!
# High arity cap lift (API)
A sum of k bare inputs can be capped with total degree O(k²).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cap

open ED ED.Torsion

variable [Quartic] [Package]

/-- A sum lift with quadratic total degree. Nothing is asserted about choices being
compatible with permutations or additional inputs set to zero. -/
class ArityAPI : Prop where
  total (I : Type) [Fintype I] : ∃ p : Mat (Poly I),
    (∀ (R : Type) [CommRing R] [Algebra K0 R] (Q : I → Mat R) (x : I → Line R),
      (∀ i, Caps (Q i) (x i)) → Caps (op p Q) (∑ i, x i)) ∧
    ∀ (R : Type) [CommRing R] [Algebra K0 R] (Q : I → Mat R) (a b),
      Built (⋃ i, entries (Q i)) (6 * Fintype.card I ^ 2) (op p Q a b)

end OAI.NumberTheory.Langlands.BlochKato.TP.Cap

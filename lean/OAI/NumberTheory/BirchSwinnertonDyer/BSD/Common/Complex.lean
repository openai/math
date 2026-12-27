module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldBasic
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Cardinality

/-!
# Embedding into the complex numbers
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Cardinal

namespace BSD.Common

/-- Embedding via any abstract isomorphism of the algebraic closure with ℂ. -/
theorem exists_equivComplex (K : Type) [NontriviallyNormedField K] [LocalFld K] :
    Nonempty (AlgebraicClosure K ≃+* ℂ) := by
  have card : #(AlgebraicClosure K) = 𝔠 := by
    apply le_antisymm
    · obtain ⟨_, _, h⟩ := PolishSpace.exists_nat_nat_continuous_surjective K
      refine (Algebra.IsAlgebraic.cardinalMk_le_max K _).trans (max_le ?_ aleph0_lt_continuum.le)
      simpa using mk_le_of_surjective h
    · exact (continuum_le_cardinal_of_nontriviallyNormedField K).trans
        (mk_le_of_injective (algebraMap K _).injective)
  apply IsAlgClosed.ringEquiv_of_equiv_of_charZero
  · rw [card]; exact aleph0_lt_continuum
  · rw [← Cardinal.eq, mk_complex, card]

/-- A choice of embedding ℚp ↪ ℂ. Not a global instance; use
`letI := padicComplex p` if an arbitrary choice is desired. -/
@[expose, instance_reducible]
noncomputable def padicComplex (p : Nat.Primes) : Algebra ℚ_[p] ℂ :=
  ((exists_equivComplex ℚ_[p]).some.toRingHom.comp (algebraMap ℚ_[p] _)).toAlgebra

end BSD.Common

end OAI.NumberTheory.BirchSwinnertonDyer

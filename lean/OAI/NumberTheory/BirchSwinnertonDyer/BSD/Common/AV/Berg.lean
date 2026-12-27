module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BergBasis
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochSelmer

/-!
# Strict marking criterion for the Bloch coefficient
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

variable (A : AV ℚ) [A.BlochSetup]

lemma flow : A.G.cof.Flow := by
  exact A.gFlow

lemma frost_iff (p : Nat.Primes) : A.G.cof.Frost p ↔ Finite (A.ShaPrimary p) := by
  exact A.g_frost_iff p

lemma marking_linearIndependent (p : Nat.Primes) :
    LinearIndependent ℚ_[p] (fun i => (A.marking i).z p) := by
  exact A.marks_indep p

lemma thaw_eq {S : Finset Nat.Primes} (g : ∀ p ∉ S, A.GoodAt (ratPlace p))
    (p : Nat.Primes) [Finite (A.ShaPrimary p)] :
    A.G.cof.thawIx S p (fun i => (A.marking i).z p) (A.selBasis p) = A.selIndex S p := by
  exact (A.isSelIndex_of g p).thaw

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV

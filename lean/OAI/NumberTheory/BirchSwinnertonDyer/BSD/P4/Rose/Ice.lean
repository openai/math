module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Marking.Mark
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Mark
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose.Fleur

/-!
# Strict marking and indices for the circle
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

lemma rose_flow : Y.obj.Flow := by
  exact Shoot.flow

lemma rose_frost (p : Nat.Primes) : Y.obj.Frost p := by
  exact (Shoot.based p).1

lemma rose_linearIndependent (p : Nat.Primes) :
    LinearIndependent ℚ_[p] (fun i => (ms i).z p) := by
  exact (Shoot.based p).2.indep

lemma rose_thaw {S : Finset Nat.Primes} (p : Nat.Primes) (h : two ∈ S) :
    Y.obj.thawIx S p (fun i => (ms i).z p) (tanBasis p) = index S p := by
  exact IsSelmerIndex.thaw (isSelIndex h p)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Rose

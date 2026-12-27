module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Geographic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Partition

/-!
Geographic atlases admit the principal-parts construction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common

variable {S : Finset Nat.Primes} {K : Type} [Field K] [NumberField K] [Places K]

variable (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K)

lemma geographic_partitions : (geographic i h r).Partitions where
  mem w := (SPlace.below ℚ w).property
  partition v _ hf _ hx :=
    geographic.hit_partition i h r (Above.fiberS K v) hf hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

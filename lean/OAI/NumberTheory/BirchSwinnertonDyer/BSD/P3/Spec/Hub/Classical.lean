module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Classical
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.Source
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Survey
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub.ClassicalImpl

/-!
# Classical Selmer specialization at the geographic atlas
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open Common Raw BSDSpec.Laurent.Impact

variable {S : Finset Nat.Primes} {K : Type} [Field K] [NumberField K] [Places K]

/-- Geographical atlas has Kummer among its allowed conditions, realizing absolute
Selmer groups via inflation. -/
lemma classicalSelmer (two : (⟨2, Nat.prime_two⟩ : Nat.Primes) ∈ S)
    (i : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (h : FieldUnram ℚ K S) (r : Ref K) :
    ClassicalSelmer (nation i h r) (source (geographic i h r)) := by
  exact classicalSelmer_impl two i h r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub

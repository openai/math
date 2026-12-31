module

public import OAI.NumberTheory.Langlands.MotionPolicy
public import OAI.NumberTheory.Langlands.Donor.Cyclo

/-!
# Policy good at every donor out of set
-/

public section

namespace OAI.NumberTheory.Langlands

theorem Donor.good_le_policyLevel {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [Evaluators K] [LevelPolicy K]
    (d : Donor K) {S : Finset Nat.Primes} (hp : d.p ∉ S) :
    d.good ≤ policyLevel K S :=
  (d.good_le_subtotal hp).trans subtotal_le_policyLevel

end OAI.NumberTheory.Langlands

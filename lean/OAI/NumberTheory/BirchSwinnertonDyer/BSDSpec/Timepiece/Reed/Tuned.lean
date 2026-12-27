module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.LensAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LengthDefs

/-!
# Tuned

Internal format of the Gauss hypothesis for use in the proof.

* real radius parameters
* one divisible ultrafilter of natural number scales
* no width-supply condition (add where needed)
-/

noncomputable section
public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open CategoryTheory BSD BSD.Common.Hodge BSD.SharedCat

variable {p : Nat.Primes} {M : Type}
variable {C : Type 1} [SmallCategory C] [Abelian C] [Length C]
variable {L : Levels} {W : Windows p (len : C → ℝ) L}

structure Tuned (τ : Tuning) (S : Stack (Cp p) M W) : Prop where
  cut (T) : IsCut S T
  tail (i d) : S.cut i (.tail d) = W.tail i d
  lengths (i F) (h : ∀ T ∈ F, T.cost ≤ i.dur) :
    colen len (S.strict i F) = W.weight * i.m * bill τ S.width F

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

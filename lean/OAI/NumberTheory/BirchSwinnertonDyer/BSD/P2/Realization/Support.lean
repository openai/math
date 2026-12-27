module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RealizationBasic

/-!
## Finite support of base probes

If two permutations agree on sufficiently many blocks, the translates
of a probe are linked: one can restrict one to the other, matching label
actions. In particular if one permutation is the identity.
-/

@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
namespace BSD.P2.Realization

def ProbeSupport (R : Realization) : Prop :=
  ∀ U : R.P.C, ∃ D : Set (Option R.Ω × ℝ), D.Finite ∧
    ∀ g k : R.Γ, (∀ c x, (c,x) ∈ D → g c x = k c x) →
      ∃ a : (R.ρ g).obj U ⟶ (R.ρ k).obj U,
        ∀ (M : Type) (x : R.B.L U M),
          R.B.pull a ((R.symm k).act x) = (R.symm g).act x

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer

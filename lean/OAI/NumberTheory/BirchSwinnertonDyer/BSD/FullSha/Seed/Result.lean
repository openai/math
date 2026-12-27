module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Raw
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Assembly.Assembly

/-!
# Raw seed points
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open Common P2

namespace Seed

open Filter

/-- Seed point construction.

Under the parameter hypotheses below, a Sha class of the indicated
ℓ-power order yields two kinds of low-height points. The local readings
of the ordinary points are predictable up to torsion labels. The switch
points give probability bounds for two prescribed readings. `Raw` also
records the ramification bounds needed later.

This construction adapts §2 of OpenAI's *Finiteness of Tate–Shafarevich
groups of abelian varieties over number fields*.
-/
theorem exists_raw (X : Surface) (S₀ : Finset Nat.Primes) :
    ∃ S, S₀ ⊆ S ∧ Avoids X S ∧ ∀ ℓ ∉ S, ∃ C E : ℕ,
      ∀ k : Knob, ∀ᶠ s in k.life, ∀ p, Params X S s p ℓ →
        (∃ x : X.A.Sha, addOrderOf x = ℓ.val ^ s.pow 102) →
        Nonempty (Raw X S C E s p ℓ) := by
  exact Assembly.exists_raw X S₀

end Seed
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

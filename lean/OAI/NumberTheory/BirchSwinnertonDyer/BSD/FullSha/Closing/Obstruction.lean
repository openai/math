module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Seed.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DetectionDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Good
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Deck
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Mat.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.RamResult
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Good
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Terminal.Result
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Geo.Output
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.ScriptAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Closing.Coda

/-!
# Closing obstruction API
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

open P2 H Filter

namespace Closing

/-- Raw seeds are impossible. -/
theorem obstruction {A : Arith.{0}} [Shifts A] [H.Good A] (T : Tape A)
    [T.Good] [T.Detection] (D : BitDeck A) (world : BSD.H.Mat.World A) (X : Surface) :
    ∃ S₀ : Finset Nat.Primes, ∀ S : Finset Nat.Primes, S₀ ⊆ S → Seed.Avoids X S →
      ∀ ℓ ∉ S, ∀ C E : ℕ, ∀ᶠ k in huge, ∀ᶠ s in k.life, ∀ p, Seed.Params X S s p ℓ →
        IsEmpty (Seed.Raw X S C E s p ℓ) := by
    obtain ⟨S₀,h⟩ := inscription X
    have := tensorSlope_good A
    refine ⟨S₀,fun S hS _ ℓ _ C E => ?_⟩
    filter_upwards [h S hS C E, Geo.eventually_ready world, eventually_bandReady X.K T,
      Terminal.eventually_sound X.K T D] with k io geo ram final
    filter_upwards [io, geo, ram, final, coda T D X.K k] with s io geo ram final cx p params
    constructor
    intro seed
    exact (cx geo ram final p params.lo params.hi).false (io p ℓ params seed).some

end Closing
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha

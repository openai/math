module

public import OAI.NumberTheory.BSD.C02.Chime.Encode

/-!
## Copy interface

On an isometric Euclidean slice. We also identify zero-size sensor
encodings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02

open RankCircuits hiding Config
open Bell Mill

class Chime.Repeats : Prop where
  records_le (p : Nat.Primes)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r : E → Site} (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {s t : Finset E} (hs : s.Nonempty) (hst : s ⊆ t)
    {α : Type} [Finite α] {β : Type} (f : α → β) :
    (∏ a ∈ t, record p f (r a)) ≤
      (∏ a ∈ s, record p f (r a)) *
      cash ((gwidth t - gwidth s) * RankCircuits.Config.rangeLog f)
  cost_records {p : Nat.Primes} (M : Market p)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r : E → Site} (hr : ∀ x y, rho (r x) (r y) = dist x y)
    {s : Finset E} (hs : s.Nonempty)
    (α : Type) [Finite α] [Nonempty α] :
    M.cost (∏ a ∈ s, record p (@id α) (r a)) = gwidth s * Real.log (Nat.card α)

  enc_mask_zero {p : Nat.Primes} {K : Type} [Field K] (v : K →+* Cp p)
    {α : Type} [Finite α] (b : Band) (f) (c) :
    enc v (Config.mask b f c 0) = record p f (scene.core c) (α:=α)

namespace Mill
export Chime.Repeats (enc_mask_zero)
end Mill

namespace Bell
export Chime.Repeats (records_le)

namespace Market
export Chime.Repeats (cost_records)
end Market

end Bell
end OAI.NumberTheory.BSD.C02

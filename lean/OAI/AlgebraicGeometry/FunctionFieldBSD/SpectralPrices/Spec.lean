module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Labels

public section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- Planar spectral prices in positive characteristic.
Used with seed `Price.summation`, `Price.edge`, `Price.width_star`. -/
class Existence : Prop where
  plane (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ P : Price K Plane, P.d = dist

end OAI.AlgebraicGeometry.FunctionFieldBSD.Prices

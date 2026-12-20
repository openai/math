module

public import OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Basic

@[expose] public section

namespace OAI.NumberTheory.HeckeWeil.Flats

open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

class API : Prop where
  exists_price (k : ℕ) : ∃ p : Price ℚ (EuclideanSpace ℝ (Fin k)), p.d = dist

end OAI.NumberTheory.HeckeWeil.Flats

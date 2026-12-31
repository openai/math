module

public import OAI.NumberTheory.Langlands.AG.Dormant.Fuel
public import OAI.NumberTheory.Langlands.AG.Dormant.Squeeze

/-! # Engine interface -/

public section
namespace OAI.NumberTheory.Langlands.AG.Dormant

universe u

class EngineAPI (k : Type) [Field k] : Prop where
  slim (C : Clock.{u} k) [Fuel C] : Slim C → Forge C
  fat (C : Clock.{u} k) [Fuel C] : Fat C → Flight C
  detect (C : Clock.{u} k) [Fuel C] (h : Slim C ∨ Fat C)
      (s : ∀ i : C.I, Strict i.atAge) (f : ∀ i : C.I, Fair i.atAge) :
    Forge C ∧ Scissors C

end OAI.NumberTheory.Langlands.AG.Dormant

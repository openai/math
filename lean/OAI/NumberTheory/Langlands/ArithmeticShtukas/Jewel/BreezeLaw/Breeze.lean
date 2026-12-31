module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Shines.Orbit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys

/-! # A station year blows and shines -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open LatticeModifications Supply Emission

class BreezeLaw : Prop where
  weather {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {U : UFrame I}
    {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records} :
    x.Grown U p s F m →
    x.Windward U F m .direct ∧ Rod.Shines U x F m

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

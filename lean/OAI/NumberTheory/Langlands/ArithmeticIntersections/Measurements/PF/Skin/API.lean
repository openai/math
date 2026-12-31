module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin.Net.Market
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Extension

/-!
# Matched market transfer theorem interface
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

class API [VerticalSystem] : Prop where
  law {N} [Nontrivial N] {B : Samples N} (G : Net B) :
    G.Sound → ∀ (M : Market B), M.Law → (G.market M).Law
  widen {N} [Nontrivial N] {B : Samples N} (G : Net B) :
    G.Sound → ∀ (M : Market B), M.Widen → (G.market M).Widen

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Skin

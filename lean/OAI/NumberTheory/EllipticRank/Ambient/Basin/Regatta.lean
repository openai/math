module

public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Fair
public import OAI.NumberTheory.EllipticRank.Ambient.Basin.Hoist
public import OAI.NumberTheory.RankCircuits.Rectangle.Gauges

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

/-- Sweep target: complete the printing on every fair boat.
See OAI.NumberTheory.RankCircuits/Rectangle/Install/Bind. -/
def Regatta [PrismAPI] : Prop :=
  ∀ z : Boat, Fair z →
    ∃ h : Printing z.toSheets, Pages (z.hoist h) ∧ Gauges (z.hoist h) ∧
      ∃ a : Air (z.hoist h), AirPage a

end OAI.NumberTheory.RankCircuits.Square

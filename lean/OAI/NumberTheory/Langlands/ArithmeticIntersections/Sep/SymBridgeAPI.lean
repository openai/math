module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sheet.Palette

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Sym
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasBridge.Bridge

/-!
# Subgradient transfer interface
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

/-- Twist paths from calibrated volumes transfer the product
subgradient property through catalysts and shuffles. -/
class SymBridgeAPI : Prop where
  bridge {F B : Type} [Field F] [NumberField F] {S : Sheet F}
      {s : Assay F B} {p} (P : S.Palette p) (pg : ∀ K, (P.ink K).HasPG)
      (H : S.Sym s p) (ta : H.Against P.vol) :
    HasBridge H.volume

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

module
public import OAI.NumberTheory.BSD.RADCOM.C15.Align
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core

namespace OAI.NumberTheory.BSD.RADCOM.Mix

public class Independence : Prop where
  independent {T : Tower} {W : Coh} {a : ℕ}
    [T.Laws] [T.Levels] [T.Bridge] [W.Coords]
    (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer] :
    0 < a → M.Supported →
      ∃ P : Fin a → T.E.Point ℚ, ∀ v : Fin a → ℤ, ∑ i, v i • P i = 0 → v = 0

public section
export Independence (independent)
end

end OAI.NumberTheory.BSD.RADCOM.Mix

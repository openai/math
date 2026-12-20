module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Raw
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.Valid
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Bridge
public import OAI.NumberTheory.BSD.RADCOM.Hub.Sat.Defs
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.NarrowLinear

namespace OAI.NumberTheory.BSD.RADCOM.Paired

/-- Raw seed supply from paired modules. -/
public class Theory : Prop where
  seed (T : Tower) [T.Laws] [T.Levels] [T.Bridge]
    (W : Coh) (P : GoodSet)
    [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    [W.RRegular P]
    (good : ∀ h : Color, ∀ p ∈ P, (h.curve T.E).Good p)
    (marker : ∀ (h : Color) (y : Finset ℕ), 2 ≤ y.card → (∀ i ∈ y, color i = .M) →
      ∃ (K : ℝ) (v : VMark T h W P), 0 ≤ K ∧ v.Strong y 1 K) :
    SF.Seed T W.N

end OAI.NumberTheory.BSD.RADCOM.Paired

module
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Stage
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Prepared
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Turn

/-!
# Raw phase markers

The output of permanent trials, before transport or group reduction.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Separation properties of raw masks. -/
structure PhaseRF.Raw {W : Coh} {P : GoodSet} (F : PhaseRF W P ⊤) : Prop where
  separates : F.Separates
  rebase {G} (s : CosetGauge ⊤ G) : F.HasTurns s → (F.relabel s.relabel).Separates

/-- The prepared markers with separation properties. -/
structure PhaseV.Raw {T : Tower} [T.CoreBridge] {W : Coh} [W.Coords]
    {P : GoodSet} [W.RRegular P]
    (v : PhaseV T W P ⊤) (y : Finset ℕ) (K : ℝ)
    (Y : Tests T W.N) : Prop extends v.Prepared y K Y where
  raw : ∀ ⦃A : HMat ℕ⦄, A.DP y → (v.phase A).Raw

namespace C07

class RawThm : Prop where
  raw {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W : Coh} [W.Coords] [W.Dense] [W.Trimmed] [W.Monster] [W.TorComplete] [W.Scaled]
    {P : GoodSet} [W.RRegular P] {Y : Tests T W.N} {K : ℝ}
    (h : Input P Y K) {y} (hy : PhaseV.Axes y) :
    ∃ v : PhaseV T W P ⊤, v.Raw y K Y

end C07
end OAI.NumberTheory.BSD.RADCOM

module
public import OAI.NumberTheory.BSD.RADCOM.C13.Setup
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Primed
public import OAI.NumberTheory.BSD.RADCOM.C12.Aligned
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI
public import OAI.NumberTheory.BSD.RADCOM.Mix.Copies

/-!
# Stage interface: translation

From the PhaseV data and the aligned spectrum,
produce a mixed system with simultaneous matched translations.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13
open C12

class Stage : Prop where
  exists_mix
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
    [EvalTheory] {G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (S : Spectrum T D n) [S.Laws] :
    Setup T D R →
    PhaseV.PrimedAll Q K R →
    S.Calibrated (Q.c.push i.c) →
    S.Aligned i.toMap (·.Ready R) (·.Ready (R.push i)) →
    ∃ M : Mix T D n, M.Core ∧ M.Energy ∧ M.Transfer ∧ M.Copies ∧ M.Translates Ps

end OAI.NumberTheory.BSD.RADCOM.C13

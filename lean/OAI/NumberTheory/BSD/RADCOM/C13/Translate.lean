module
public import OAI.NumberTheory.BSD.RADCOM.C13.Setup
public import OAI.NumberTheory.BSD.RADCOM.C07.D.Primed
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.C13.Reference
public import OAI.NumberTheory.BSD.RADCOM.Mix.TransferAPI

/-!
# Translation service
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C13

class Translate : Prop where
  translates
    {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
    {W D : Coh} [W.Coords] [D.Coords]
    [W.TorComplete] [D.TorComplete] [W.Scaled] [D.Scaled]
    {Ps : GoodSet} [W.RRegular Ps] [D.RRegular Ps]
    [EvalTheory] {G : QGroup}
    (i : W.Strong D) [i.Coords] (Q : Tests T W.N)
    (R : Rotation (W.evalBase Ps) G) (K : ℝ)
    {n : ℕ} (M : Mix T D n) [M.Core] [M.Energy] [M.Transfer] :
    Setup T D R →
    PhaseV.PrimedAll Q K R →
    M.Calibrated (Q.c.push i.c) →
    M.Aligned i.toMap (·.Ready R) (·.Ready (R.push i)) →
    M.Translates Ps

end OAI.NumberTheory.BSD.RADCOM.C13

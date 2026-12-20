module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Input
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.PadSupply
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C03.Coh.LinearDefs
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LimitHere

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag
universe u

class ExtensionTheory : Prop where
  extension [UPTheory] [EvalTheory] {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    [D.Linear KB] (L : Joint U W D) [L.Here] (i : L.Const) [i.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G)
    [R.rotor.action.Optimal] (pad : R.rotor.action.PadSupply)
    (T : Tower) [T.Laws] :
    Extension T L i.toMap R.rotor.action (·.Ready R) (·.Ready (R.push i.toStrong))

end OAI.NumberTheory.BSD.RADCOM.Renew

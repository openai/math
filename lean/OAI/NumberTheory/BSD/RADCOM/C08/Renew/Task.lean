module

public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Ability
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Ready
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Rotation
public import OAI.NumberTheory.BSD.RADCOM.C03.Limit.Diag
public import OAI.NumberTheory.BSD.RADCOM.C03.Lit.LimitHere

/-!
# Single-line renewal theorem (statement)

See `OAI.NumberTheory.BSD.RADCOM.C08.Renew.Ability`. In a here-compatible constant strong
extension to an unrestricted ultralimit we have simultaneous ability
to renew all ready phase RFs according to bare vertical data. No
assumptions of existence of ready phase RFs.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh
universe u

class AbilityTheory : Prop where
  ability [UPTheory] [EvalTheory] {ι : Type u} [Small.{1} ι]
    {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] [W.Scaled] [D.Scaled] [W.TorComplete] [D.TorComplete]
    (L : Limit U (fun _ => W) D) [L.Here] (i : L.Const) [i.Here]
    {S : GoodSet} {G : QGroup} (R : Rotation (W.evalBase S) G) :
    Ability L.toUltra i.toMap R.rotor.action (·.Ready R) (·.Ready (R.push i.toStrong))

end OAI.NumberTheory.BSD.RADCOM.Renew

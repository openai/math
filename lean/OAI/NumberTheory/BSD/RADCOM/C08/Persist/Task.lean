module
public import OAI.NumberTheory.BSD.RADCOM.C08.Persist.Defs
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Rotor

public section
namespace OAI.NumberTheory.BSD.RADCOM.C08

class Persistence : Prop where
  preserve
    [EvalTheory] {W V : Coh} [W.Here] [V.Here]
    (F : W.Strong V) [F.toMap.Here]
    {P : GoodSet} {G : QGroup}
    (R : Rotation (W.evalBase P) G) (S : Rotation (V.evalBase P) G)
    (hr : R.Haar) (hs : S.Haar)
    (compat : ∀ p ω, S.h p ω = R.h p (F.toMap.eval (some p.val) ω)) :
    F.PreserveCore R.rotor.action S.rotor.action

end OAI.NumberTheory.BSD.RADCOM.C08

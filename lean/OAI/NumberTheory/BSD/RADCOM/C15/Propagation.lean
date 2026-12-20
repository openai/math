module
public import OAI.NumberTheory.BSD.RADCOM.C15.Found
public import OAI.NumberTheory.BSD.RADCOM.Mix.Restore
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix

class PropagationThm : Prop where
  propagates {T : Tower} {W : Coh} {a : ℕ} [T.Laws] [W.Zonal]
    (M : Mix T W a) [M.Laws] [M.Action] [M.Energy] [M.Transfer] [M.Restores] :
    M.Propagates

end OAI.NumberTheory.BSD.RADCOM.Mix

module

public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.C02.SepCat

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

class PermService : Prop where
  hasPerm {C : Sheet} [C.Length] [C.Complete] [C.Linear ℚ] {D₀ : ℕ → ℕ} :
    Sep.CatSep D₀ C → HasPerm C

end OAI.NumberTheory.BSD.RADCOM

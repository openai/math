module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Exact

/-!
# Alias for canonicalPP
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map

abbrev regPP {C D : Sheet} [C.Reg]
    (F : C.Map D) [F.MidExact] [F.ClosedSub] : F.PP :=
  F.canonicalPP

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map

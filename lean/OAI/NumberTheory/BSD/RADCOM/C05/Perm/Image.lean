module
public import OAI.NumberTheory.BSD.RADCOM.C05.Perm.Defs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.MapDefs

/-!
# Transport of the separating permutations property
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM

class HasPerm.MapService : Prop where
  transfer {C D : Sheet} [C.Ab] [C.Length] [C.Complete] [D.Ab] [D.Length] [D.Complete]
      (F : C.Map D) [F.Total] [F.PP] [F.LengthPreserving] :
    HasPerm C → HasPerm D

end OAI.NumberTheory.BSD.RADCOM

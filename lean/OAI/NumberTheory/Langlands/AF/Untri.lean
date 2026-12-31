module

public import OAI.NumberTheory.Langlands.TriAc

/-!
# Functors via additive categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AF

open CategoryTheory

variable {C D : TriCat.{0}} (F : AF C.ac D.ac)

def untri : C ⥤ D where
  obj X := D.unpack (F (C.pack X))
  map f := (F.map (C.packMor f)).untri
  map_id X := congrArg Mor.untri (F.map_aid (C.pack X))
  map_comp f g := congrArg Mor.untri (F.map_seq (C.packMor f) (C.packMor g))

instance : F.untri.Additive where
  map_add {_ _} f g := congrArg Mor.untri (F.map_add (C.packMor f) (C.packMor g))

end OAI.NumberTheory.Langlands.AF

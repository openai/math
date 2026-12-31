module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal

/-! # Underlying categorical functor for changing rolls -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands

open CategoryTheory
open scoped Ac in
abbrev AF.inRoll {A B : Ac} (F : AF A B) : A ⥤ B where
  obj := F.obj
  map := F.map
  map_id := F.map_aid
  map_comp := F.map_seq

end OAI.NumberTheory.Langlands

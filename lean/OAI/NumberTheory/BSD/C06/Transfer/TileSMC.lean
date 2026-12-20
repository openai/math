module
public import OAI.NumberTheory.BSD.C06.Transfer.TileRep
public import OAI.NumberTheory.BSD.Cat.SMC.Stage

/-!
# The tile category as an SMC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open Cat Cat.SMC

variable {R : Type} [CommRing R] [StarRing R] [TrivialStar R]
  [Preorder R] [IsOrderedAddMonoid R]

namespace Tile

variable (R) in
@[implicit_reducible] def smc : SMC where
  Obj := Tile R
  Hom' := Edge
  id' := id
  comp' := Edge.comp
  id_comp' := id_comp
  comp_id' := Edge.comp_id
  assoc' := Edge.comp_assoc

@[implicit_reducible] def sObj (a : Tile R) : (smc R).Obj := a

def permIso (a b : Tile R) (e : a.ι ≃ b.ι) (h : a.A.reindex e = b.A) :
    a.sObj ≅ˢ b.sObj where
  hom := perm a b e h
  inv := perm b a e.symm (reindex_symm h)
  inv_hom := perm_symm_perm e h
  hom_inv := perm_perm_symm e h


instance : (smc R).Tensor where
  obj := block
  unit := unit _
  map := Edge.block
  assoc _ _ _ := permIso _ _ _ (assoc_width ..)
  braid _ _ := permIso _ _ _ (braid_width ..)
  unitLeft _ := permIso _ _ _ (unitLeft_width ..)
  unitRight _ := permIso _ _ _ (unitRight_width ..)
  map_id := id_block_id
  map_comp := Edge.comp_block
  assoc_nat := assoc_nat
  braid_nat := braid_nat
  unitLeft_nat := unitLeft_nat
  unitRight_nat := unitRight_nat
  pentagon := pentagon
  triangle := triangle
  symmetry := symmetry
  hexagon := hexagon

theorem smc_assoc (a b c : Tile R) :
    (a.sObj.assoc b.sObj c.sObj).hom = assoc a b c := rfl

theorem smc_braid (a b : Tile R) :
    (a.sObj.braid b.sObj).hom = braid a b := rfl

theorem smc_unitLeft (a : Tile R) :
    a.sObj.unitLeft.hom = unitLeft a := rfl

theorem smc_unitRight (a : Tile R) :
    a.sObj.unitRight.hom = unitRight a := rfl

end Tile

open ShaFiniteness

namespace TileRep

variable {C : Stage}

@[implicit_reducible] def toSMC (F : TileRep R C) : (Tile.smc R).Fun C.smc where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

@[implicit_reducible] def ofSMC (F : (Tile.smc R).Fun C.smc) : TileRep R C where
  obj := F.obj
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

end TileRep
end OAI.NumberTheory.BSD

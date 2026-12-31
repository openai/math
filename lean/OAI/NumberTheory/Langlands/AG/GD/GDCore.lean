module

public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.GD.Basic

/-! Base change of GD to perfect cores. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [CommRing k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {X : Space k} (G : GD X)

def onCore : GD (X.onCore p) where
  arr := G.arr.onCore p
  src := G.src.onCore p
  tgt := G.tgt.onCore p
  id := G.id.onCore p
  inv := G.inv.onCore p
  comp := G.comp
  map_comp φ _ _ _ := G.map_comp (core.map p φ) ..
  src_id := G.src_id
  tgt_id := G.tgt_id
  src_inv := G.src_inv
  tgt_inv := G.tgt_inv
  src_comp := G.src_comp
  tgt_comp := G.tgt_comp
  id_comp := G.id_comp
  comp_id := G.comp_id
  comp_inv := G.comp_inv
  inv_comp := G.inv_comp
  assoc := G.assoc

def coreProj : (G.onCore p).Map G (X.coreProj p) where
  arr := G.arr.coreProj p
  src _ := G.src.naturality _ _
  tgt _ := G.tgt.naturality _ _
  comp _ _ _ := G.map_comp _ _ _ _

end OAI.NumberTheory.Langlands.AG.GD

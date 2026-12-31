module

public import OAI.NumberTheory.Langlands.AG.GD.Fresh
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.MiniEtale
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-!
# Tile ampleness on quasi-compact étale layers
-/

public section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space

class BalconyAPI (k : Type) [Field k] : Prop where
  tile {X Y : Space k} {G : GD X} {H : GD Y} (hx : PerfectQP X)
    (a : G.Fresh) (flat : Flat G.src)
    {f : Y ⟶ X} (F : H.Map G f) (c : F.Cart)
    (hy : Charted Y) (e : MiniEtale f) :
    G.TileAmple f (.one Y)

end OAI.NumberTheory.Langlands.AG

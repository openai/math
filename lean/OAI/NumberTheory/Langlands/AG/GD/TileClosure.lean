module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.AG.AmpleAPI

import OAI.NumberTheory.Langlands.AG.GD.TilePositive
import OAI.NumberTheory.Langlands.AG.GD.TileFiber
import OAI.NumberTheory.Langlands.AG.GD.TileCover
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure
import OAI.NumberTheory.Langlands.AG.ExtensionClosure

/-! # Closure for tile theorems -/

public section
namespace OAI.NumberTheory.Langlands.AG.GD

theorem tileAPI (k : Type) [Field k] [ChartDimAPI k] [AmpleAPI] : TileAPI k := by
  have := properDescent k
  have := extensionAPI
  have := clear k
  exact {
    of_hull := fun hb _ hr => tile_hull hb hr
    positive := tile_positive
    of_positive := fun h hb _ hr => tile_of_positive h hb hr
    transfer := fun h hb _ F => tile_transfer h hb F
    tileAmple_of_relAmple := tileAmple_rel
    inside := fun h hb _ hp _ hs => tile_inside h hb hp hs
    cover := fun h hb _ hs => tile_cover h hb hs
    weakAt_of_fiberwise := fun h hb _ F => tile_fiber h hb F
  }

end OAI.NumberTheory.Langlands.AG.GD

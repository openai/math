module

public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.AG.GD.Airy
public import OAI.NumberTheory.Langlands.AG.FlatDefs

/-! # Geometry for charge certificates -/

public section

namespace OAI.NumberTheory.Langlands.AG.GD

variable {k : Type} [Field k] {X : Space k}

/-- Geometric conditions common to the support arguments for charge
certificates. -/
structure Floor (G : GD X) : Prop where
  chart : Charted X
  airy : G.Airy
  tiled : G.Tiled
  flat : Flat G.src

end OAI.NumberTheory.Langlands.AG.GD

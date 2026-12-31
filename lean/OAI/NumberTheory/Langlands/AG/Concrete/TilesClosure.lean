module

public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.GD.Extraction
public import OAI.NumberTheory.Langlands.AG.ProperDescent
import OAI.NumberTheory.Langlands.AG.GD.TileClosure
import OAI.NumberTheory.Langlands.AG.GD.ExtractionClosure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure

/-!
# Tile law closures
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.Concrete

open Set _root_.CategoryTheory AG Space

attribute [local instance] ampleAPI chartDim

variable (k : Type)

scoped instance [CommRing k] : ProperDescent k := by
  exact properDescent k

variable [Field k]

scoped instance : GD.ExtractionAPI k := by
  exact GD.extractionAPI k

scoped instance : GD.TileAPI k := by
  exact GD.tileAPI k

end OAI.NumberTheory.Langlands.AG.Concrete

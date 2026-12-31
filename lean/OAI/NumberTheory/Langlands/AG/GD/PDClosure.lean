module

public import OAI.NumberTheory.Langlands.AG.GD.PD
import OAI.NumberTheory.Langlands.AG.GD.PD.PDReal
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.GD.TileClosure
import OAI.NumberTheory.Langlands.AG.ExtensionClosure
import OAI.NumberTheory.Langlands.AG.TileClearing

/-! # Proper descent tests -/

public section

namespace OAI.NumberTheory.Langlands.AG.GD

theorem pdAPI (k : Type) [Field k] : PDAPI k := by
  have := chartDim k
  have := ampleAPI
  have := tileAPI k
  have := extensionAPI
  have := clear k
  exact PD.proof

end OAI.NumberTheory.Langlands.AG.GD

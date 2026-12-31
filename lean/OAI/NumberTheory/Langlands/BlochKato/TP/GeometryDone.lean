module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Geometry
public import OAI.NumberTheory.Langlands.BlochKato.TP.Descent
public import OAI.NumberTheory.Langlands.BlochKato.TP.Spray
import OAI.NumberTheory.Langlands.BlochKato.TP.GeometryProof
import OAI.NumberTheory.Langlands.BlochKato.TP.DescentProof
import OAI.NumberTheory.Langlands.BlochKato.TP.SprayProof

/-!
# Closures of edge geometry blocks
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

theorem edgeGeometryDone : HaveEdgeGeometry := by
  exact haveEdgeGeometry

theorem guardDescentDone : HaveGuardDescent := by
  exact haveGuardDescent

theorem sprayDone : HaveSpray := by
  exact haveSpray

end OAI.NumberTheory.Langlands.BlochKato.TP

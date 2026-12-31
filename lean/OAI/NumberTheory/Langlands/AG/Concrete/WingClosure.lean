module

public import OAI.NumberTheory.Langlands.AG.Wing.Lit
public import OAI.NumberTheory.Langlands.AG.Wing.Stage
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.Wing.Light
import OAI.NumberTheory.Langlands.AG.Wing.Procession
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.Concrete.BlowupClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.GD.ApproxTransport
import OAI.NumberTheory.Langlands.AG.Concrete.StageClosure
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProjB.CellTotal
import OAI.NumberTheory.Langlands.AG.CartierProof

/-! Closes the wing APIs. -/

public section
namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

attribute [local instance]
  ampleAPI Grass.api chartedAPI ProjB.cellAPI cartierAPI

@[scoped instance] theorem hasWingAPI : Wing.WingAPI k p := by
  have := chowField k p
  have := ZeroCast.charP k p
  exact Wing.wingAPI

@[scoped instance] theorem hasTorchAPI [Infinite k] : Wing.TorchAPI k p := by
  have := ZeroCast.charP k p
  apply Wing.torchAPI
  intro _ _ _ _ _ u _ _
  exact GD.Approximable.iff u

end OAI.NumberTheory.Langlands.AG.Concrete

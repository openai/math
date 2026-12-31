module

public import OAI.NumberTheory.Langlands.AG.Calibration
public import OAI.NumberTheory.Langlands.AG.ChowConcrete

import OAI.NumberTheory.Langlands.AG.Orbit.Calibration
import OAI.NumberTheory.Langlands.AG.Net.StackClosure
import OAI.NumberTheory.Langlands.AG.Net.TowerClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.Concrete.RegClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Charted.CanChart
import OAI.NumberTheory.Langlands.AG.WK.EGAPI.ClosureEG

import OAI.NumberTheory.Langlands.AG.AffineDescent

/-!
# Calibration closure
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG.Concrete

variable (k : Type) [Field k] [ChowField k]

@[scoped instance 100]
theorem eoCalibrationAPI : EOCalibrationAPI k := by
  exact Orbit.calibration k (fun x a f => x.goodNet a f)

end OAI.NumberTheory.Langlands.AG.Concrete

module

public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.Engine
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.Tie
public import OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking.History

/-!
# Inside an execution

For locking, in addition to a good physical history we need to see
**all** the input rows at which the slot engines were run, at least
for slots of nonnegative birth index. This lets us apply the
calibration/interpolation argument. The ties span the whole finite
age window.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.StableCascade
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates
open scoped OAI.Analysis.VectorCalculus

@[expose] public noncomputable section

namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

open Analysis.AsymptoticField StableCascade.RegularStages StableCascade.Budget
  StableCascade.ControllerOperation StableCascade.Calendar StableCascade.Mesh StableCascade.PhysicalCascade
open scoped Analysis.VectorCalculus.FastVector FastCol Fast Arrow.RawVS

variable [Scale] [Params] [Width] [Calendar]

structure Execution (i : ℕ) extends History i where
  row : ℕ → Row i

namespace Execution

variable [Engine] [Almanac] [Markers] [Cinema]

structure Sound {i} (x : Execution i) (p : GeoBudget) : Prop where
  good : x.toHistory.Good p
  film (b : ℕ) : x.film b = Engine.movie (x.row b)
  norm (b) : ‖(x.row b).1‖ ≤ Mesh.outer i / 100
  tie (b) : (Engine.slot i).Tie (x.row b) (x.row (b + 1))
  first : (x.row 0).1.b = (Engine.give (shape i).padded).b

end Execution

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.Locking

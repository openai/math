module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIRawBasic

/-!
# Spatial properties of the pump-relative action coefficients
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open RM Matrix Filter
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open MeasureTheory

class CoeffLiving [RawKit] : Prop where
  base_per [Period] [StagePt] (hp : Background pump) : Per baseMatrix
  base_memLp [Period] [StagePt] (hp : Background pump) : MemLp baseMatrix ⊤ cylVol
  base_reflect [Period] [StagePt] (hp : Background pump)
      (r : Reflection) {p : ESU} (hne : ESU.z p ≠ 0) :
    baseMatrix p * viaPhaseMat r p.2 = viaPhaseMat r p.2 * baseMatrix (r.map p)
  tri_per [Period] [StagePt] (hp : Background pump) (a i j) :
    Per (fun p => triCoeff p a i j)
  tri_memLp [Period] [StagePt] (hp : Background pump) (a i j) :
    MemLp (fun p => triCoeff p a i j) ⊤ cylVol
  quart_per [Period] (a b i j) :
    Per (fun p => quartCoeff p a b i j)
  quart_memLp [Period] (a b i j) :
    MemLp (fun p => quartCoeff p a b i j) ⊤ cylVol

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action

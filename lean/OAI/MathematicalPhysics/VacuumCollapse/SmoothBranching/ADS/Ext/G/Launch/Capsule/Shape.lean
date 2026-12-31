module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule.Fitted
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.PayG

/-!
# Near the whole rim

Reflecting proof (ADS G end). Capsule charts can be used all along
the rim. In particular they identify the blank metric used in
reconstruction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc AxK Wave Wave.Pr Screen
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [Dress] [Aria] [Capsule]

def rim : Set (KV 4) := {x | High 0 (z x)}

structure Shape (σ : Bool) (x : KV 4) : Prop where
  back : enter σ (disk σ x) = x
  chi : chi (disk σ x) = srad x
  scale : kZ (disk σ x) = omega x
  aim : rayUnit (disk σ x) = aim x
  hol : Hol (disk σ) (disc 0 x)
  spatial : Price 0 (ksp (disk σ x))
  price : Price 0 (Cal.Jac (disk σ) x)
  jac : Cal.Jac (enter σ) (disk σ x) * Cal.Jac (disk σ) x = 1
  radial : ∃ a : K, Cal.Jac (disk σ) x *ᵥ dr x = a • ktx 0 (ksp (disk σ x))
  backdrop : wrap σ backdrop x = drum.blank x

/-- The chart around the wall and its relation to the body metric. -/
class Chart : Prop where
  shape (σ) : ∀ x ∈ rim, Shape σ x
  display : drum = Aria.booth.drum
  pull : ∀ x ∈ rim, x ∈ Aria.realm → Aria.chart.pull x = disk true x
  canvas {ξ} (hξ : Vol ξ) {x} (hx : x ∈ yard) : Drums.Canvas drum (cloth ξ) (c 174) x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Launch.Capsule

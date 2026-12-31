module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Atlas

/-!
# Meridian projection

Conveniences for the chart of `T.Atlas`, near the critical equatorial
circle (ADS `ttorus`). Here are domain and image, projection
to meridian variables, Jacobian conventions and reversal.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Matrix
open ZoomCalc AxK T

variable [Request] [Design] [Block]

/-- Chart domain (fiber subspace not shown). -/
def thin : Set (KV 2) := {x | Shadows x 0}

/-- Chart image. -/
def tube : Set (KV 4) :=
  {y | Shadows (srad y) 3 ∧ Shadows (y 3) 0}

/-- Part of the tube at **positive valuation** distance. -/
def cone : Set (KV 4) :=
  {y | High 0 (srad y - 3) ∧ High 0 (y 3)}

/-- Reversal in isothermal coordinates. -/
def swap (x : KV 2) : KV 2 :=
  vec2 (x 0) (-(x 1))

/-- Reversal in the full chart. -/
def flipMat : KMat 4 4 :=
  Matrix.diagonal (vec4 (-1) (-1) 1 (-1))

def switch (v : KMat 4 4) : KMat 4 4 :=
  flipMat * v * flipMat

/-- Center of the fiber. -/
def atX (x : KV 2) : KV 4 := stack2 0 x

def point (x : KV 2) : KV 4 := Atlas.chart (atX x)
def jac (x : KV 2) : KMat 4 4 := Atlas.chartJac (atX x)

/-- Projection to the meridian. -/
def project (y : KV 4) : KV 2 :=
  Atlas.unmer (vec2 (srad y) (latitude y))

/-- Forward chart Jacobian as a function on the target. -/
def jacAt (y : KV 4) : KMat 4 4 :=
  let c := y 1 / cylrad y
  let s := y 2 / cylrad y
  rows4 (vec4 1 0 0 0) (vec4 0 c (-s) 0) (vec4 0 s c 0) (vec4 0 0 0 1) *
    jac (project y)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Mer

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Ann
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Chart of the junction chamber

ADS `jbelt` / `dstations`, junction slabs in the gap.

This is the coordinate datum used to operate on the junction slab near its chosen
pitch. The junction solves in Penrose coordinates; `Room` connects those coordinates
with both
* the actual annular chart (thus the foliation used for transport along gliders), and
* computational Cartesian, the global coordinates for the exterior operations.

Here we keep just the fields in use; placement, chart construction, etc. needn't be
visible to the PDE solver. We also name here some common widths and cutoffs for
assembling the solution; see below.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Zoom]

/-- Coordinates:
* computational Cartesian `X`: depth = `ann.level X`
* annular chart `q`: pitch = `q 2`, depth = `ann.x (q 2)`
* **unscaled** moving frame `y`: Gaussian normal coordinate = `y 2`
* Penrose `u`: `y = dil α u`

Depth increases toward the active side. The Gaussian normal is for the trained
pilot; its coordinate increases toward the quiet side.
-/
structure Room where
  ann : T.Glide.Ann K
  /-- Junction pitch. -/
  pJ : K
  /-- Normalizing length for the pilot. -/
  len : K
  /-- Unscaled moving → annular. -/
  deploy : X4 → X4
  /-- Annular → unscaled moving. -/
  fold : X4 → X4

namespace Room

variable (r : Room)

/-- Junction depth. -/
def xJ := r.ann.x r.pJ

/-- Unscaled moving → Cartesian. -/
def φ (y : X4) : X4 := r.ann.chart (r.deploy y)

/-- Cartesian → unscaled moving (local branch). -/
def ψ (c : K × K) (X : X4) : X4 := r.fold (r.ann.unchart c X)

end Room

namespace Params

variable [Request] [Design] [Forecast] (p : Params)

/-! ## Edges

The quiet edge used for testing and its counterpart on the active side, given
here as unscaled Gaussian normal coordinates. -/

/-- Quiet edge. -/
def edge : K := mon (p.fy (1.1 * p.w))

/-- Other edge (active). Lies outside the support of all junction changes. -/
def other : K := -mon (p.fy (0.335 * p.w))

/-! ## Through

We hand the solution through to a smaller depth on the quiet side. -/

/-- Valuation of `front`. -/
def frontCost : ℝ := p.fy (p.β + 0.05 * p.w)

/-- Exit depth (n⁻¹ times a small power). -/
def front : K := mon p.frontCost

/-- Wake cutoff on the load. -/
def χ (x : K) : K := K.smoothTransition ((x / p.front - 0.58) / 0.04)

/-- Wake cutoff, later stage raising precision. -/
def χhi (x : K) : K := K.smoothTransition ((x / p.front - 0.76) / 0.06)

/-- Cutoff used for the extension to the other side of depth zero. -/
def χtail (x : K) : K := K.smoothTransition (x / p.front + 2)

end Params

/-! ## Middle tapers -/

/-- Turns on across the middle. -/
def snap (r : K) : K := K.smoothTransition ((r + 1) / 2)

/-- For extending a source through the middle. -/
def shade (r : K) : K := K.smoothTransition (r + 3)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

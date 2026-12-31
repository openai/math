module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawCore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Hall.RSiloHall
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWire

/-!
# Low criterion for nomination

The geometry of a packet will work with nominations having sufficient
width and small secular drift. Here we express global criteria
(concerned also with extensions outside the actual test regions), joint
in the spectator. Additional requirements, such as exact agreement
in a near-annular region, can be used separately. Compare ADS dann,
breact on nominations and apertures.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom]

/-- Secular closeness to the fixed reference metric through low orders. -/
def Drift (venue : Cloth K) (g : K → Cloth K) (ε : K) : Prop :=
  ∀ n : ℕ, n ≤ 6 → ∀ (vx : K × K4) (hs : Fin n → K × K4),
    (∀ j, |(hs j).1| ≤ 1) → (∀ j i, |(hs j).2 i| ≤ 1) →
    ∀ i k, |iterZ n (fun z : K × K4 => g z.1 z.2 - venue z.2) vx hs i k| ≤ ε

variable [Request] [Design] [Block]

/-- Drift allowance. -/
def Hall.err (h : Hall K) : K :=
  h.d ^ (if h.lane = .main then Block.s 650 else Block.s 560)

/-- Broad criterion (used in particular for nomination). -/
structure Taut (w : ℝ) (h : Hall K) (venue : Cloth K) (g : K → Cloth K) : Prop where
  width : UniformZ w (Function.uncurry g)
  symm (v x) : (g v x).IsSymm
  drift : Drift venue g h.err
  fake (v x) (hr : 6 ≤ Hall.radius x) : g v x = venue x

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

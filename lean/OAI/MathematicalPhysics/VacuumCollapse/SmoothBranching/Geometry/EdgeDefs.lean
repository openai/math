module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.HorizonSheet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.TubeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPath

/-!
# Intrinsic edge and regimes for calibration

Ac1.1–2. The E horizon, when available, will be intrinsic via finite past.
Here we name its **lift** (`edge`) and specify two regimes of interest for it:

* `StrictEdge` is used anywhere along a strict access path.
* `NorthEdge` is used for the non-clear alternatives in a crossing regime.
  It specifies north–south dynamics and aligns the source with the pin upper root.
  It includes only the bunching condition at the sink, not any multiplier condition
  at the source: this will come from that of the pin. At split it entails the strict
  regime.

We include bunching with a few orders to spare, sufficient to transfer at the indicated
order directly without derivative losses accumulating. We suppress regularity
requirements on metrics in these definitions.

`InShell` can also be used for the I horizon (different time dynamics, same facing).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

@[expose] public section
noncomputable section

open Bichar Set

namespace Sheet

structure InShell (h : Sheet) (a b : ℝ) : Prop where
  bounds (s x) : h.r s x ∈ Ioo a b
  face (s x) : 0 < h.facing s x

variable (h : Sheet) (g : Met) (a b : ℝ)

/-- Strict pre translates back to strict pre, with a margin. -/
def Clamped : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y, (Lor.ofSlice g).Causal (shell a b) x y → h.gap y ≤ -ε → h.gap x ≤ -δ

def FinitePast : Prop :=
  ∀ y, h.gap y < 0 → ∃ T, ∀ x, (Lor.ofSlice g).Causal (shell a b) x y → T ≤ x 0

/-- The edge property. -/
structure Edge : Prop extends Valid h g, InShell h a b where
  finite : h.FinitePast g a b

/-- Dynamics with marked orbits and bunching at the sink. -/
structure North (h : Sheet) (g : Met) (J : ℕ) (src sink : ℝ → V 3) : Prop extends
    NS h g 1 src sink where
  decay : ∀ i ≤ J + 5, DecayAt 1 (h.m g * h.a g ^ i) sink

end Sheet

def edge (g : Met) (a b : ℝ) : Sheet :=
  Classical.epsilon (fun h => h.Edge g a b)

structure HasEdge (g : Met) (a b : ℝ) (J : ℕ) : Prop extends
    Sheet.Edge (edge g a b) g a b where
  high : (edge g a b).Reg J

structure StrictEdge (g : Met) (a b : ℝ) (J : ℕ) : Prop extends HasEdge g a b J where
  strict : (edge g a b).Strict g 1 (J + 5)

structure NorthEdge (g : Met) (a b : ℝ) (J : ℕ) (e : Phase) : Prop extends HasEdge g a b J where
  north : ∃ src sink, (edge g a b).North g J src sink ∧ (edge g a b).phase 0 (src 0) = e

/-- Crossing regime with the marked edge requirement for the smooth-horizon branch. -/
structure Healthy (g : Met) (P a b : ℝ) (creased : Bool) (J : ℕ) (K : Set (V 3)) : Prop where
  crossing : Pin.Crossing g P K
  north : ∀ e, Pin.Up g P K e → creased = false → NorthEdge g a b J e

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

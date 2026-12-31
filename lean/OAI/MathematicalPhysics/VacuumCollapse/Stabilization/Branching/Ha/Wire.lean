module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Cable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ground.StabRegDefs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

/-!
# Gauges and approximation for channel profiles

We hold the discrete keys and short-slab span fixed; vary all remaining
data as an array (`Sheet`). Also define `Setup.Approx`, a convergence
condition on a family of setups which among other things controls supports
from above.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching

open SmoothBranching.Ultra Set
open scoped ENat Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

abbrev Setup.iso (k : ℕ) : Gauge (ℕ → Ground Setup.Wire) :=
  .pi fun _ => Ground.Iso k univ

abbrev slotsGauge {E : Type*} [Norm E] : Gauge (Slots E) :=
  .pi fun _ => .pi fun _ => .ofNorm

abbrev Sheet :=
  (ℕ → Ground Setup.Wire) × Ground Paint.Wire × (ℤ → ℝ) × Slots ℝ

def Scene.sheet (s : Scene) : Sheet :=
  (s.setup.wires, s.paint.wires, s.paint.bias, s.xi)

def Score (k : ℕ) : Gauge Sheet :=
  .prod (Setup.iso k) (.prod (Ground.Iso k univ)
    (.prod (.pi fun _ => .ofNorm) slotsGauge))

structure Shape (k : ℕ∞) (s : Scene) : Prop where
  smooth : s.Smooth k
  timed : ∃ pad > 0, s.Timed pad
  span_pos : 0 < s.setup.span

namespace Setup

def Xsensors (s : Setup) : Set (V 4) := ⋃ i, footprint (s.recvX i)

def Xsenders (s : Setup) : Set (V 4) := ⋃ i, footprint (s.sendX i)

def Csensors (s : Setup) : Set (V 4) := ⋃ i, footprint (s.recvC i)

def Csenders (s : Setup) : Set (V 4) := ⋃ i, footprint (s.sendC i)

def Asensors (s : Setup) : Set (V 4) := ⋃ i, footprint (s.recvA i)

def Asenders (s : Setup) : Set (V 4) := ⋃ i, footprint (s.sendA i)

structure Upper (s t : Setup) (ε : ℝ) : Prop where
  recvX : t.Xsensors ⊆ Metric.thickening ε s.Xsensors
  sendX : t.Xsenders ⊆ Metric.thickening ε s.Xsenders
  recvC : t.Csensors ⊆ Metric.thickening ε s.Csensors
  sendC : t.Csenders ⊆ Metric.thickening ε s.Csenders
  recvA : t.Asensors ⊆ Metric.thickening ε s.Asensors
  sendA : t.Asenders ⊆ Metric.thickening ε s.Asenders

structure Approx (k : ℕ) (s : Setup) (t : Hy Setup) : Prop where
  keys : Ev (s.Keys t)
  wires : t.wires - s.wires ≺₀g[Setup.iso k] 1
  upper : ∀ ε > 0, Ev (s.Upper t ε)

end Setup

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha

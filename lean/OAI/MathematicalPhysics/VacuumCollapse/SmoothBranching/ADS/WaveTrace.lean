module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ExteriorEllAxial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Gate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Outer
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Align.Twist
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Canvas.PastLaunchCanvasGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.BudgetScale

/-!
# Comparing the fill and the pump

A junction for aligning the short exterior and the long reversal.
Here time increases towards the **past**, in unshifted coordinates.
We provide a smooth comparison fill for the exterior and identify
it with the pump, up to a tolerance of m times polynomial losses
in 1/M. The identification is by a small change of gauge which
respects the markings *exactly*, with exact parity.

`Trace`: data prepared before diagonalization.
`TraceAPI`: contract, after.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

section
namespace Ext.G
open Ultra

/-- Exterior wall twist after time reversal. -/
def Outer.twist [Request] [Design] [Scene] [Outer] : Hy Align.Twist :=
  { clock := fun t => Outer.rate * t
    rot := fun t => (Ax.rotM (-(Outer.spin * t))).submatrix Fin.succ Fin.succ }

@[instance_reducible]
def Outer.diag [Request] [Design] [Blocks] [Diag] [∀ [Track], Outer] : Outer where
  g := takeDiag Outer.g
  mass := takeDiag Outer.mass
  period := takeDiag Outer.period
  rate := takeDiag Outer.rate
  spin := takeDiag Outer.spin
  angle := takeDiag Outer.angle
  short := takeDiag Outer.short
  beats := takeDiag Outer.beats

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.G.Outer.diag

end Ext.G
end

namespace Wave

open Ultra Canvas Ext.G WGeo
open scoped Real Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise

variable [Request] [Design]

class Trace [Scene] where
  /-- Comparison fill in body coordinates. -/
  fill : Hy (V 4 → Mat 4 4)
  /-- Body chart to laboratory (in polar Canvas coordinates). -/
  b : Hy Gauge

@[instance_reducible]
def Trace.diag [Blocks] [Diag] [∀ [Track], Trace] : Trace where
  fill := takeDiag Trace.fill
  b := takeDiag Trace.b

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Trace.diag

local notation "F" => Trace.fill
open Trace

class TraceAPI [Scene] [Puffer] [Outer] [Trace] : Prop where
  fill_basic : Ev (∀ p ∈ Canvas.tube 0.65, Basic 1 ∞ F p)
  fill_close {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.65) →
    AllJetAt .base (M ^ (0.435 : ℝ)) (F - emptyMetric) p
  fill_center {t : Hy ℝ} : Ev (|t| ≤ 0.65) → ‖F (tx t 0) - eta 4‖ ≲[(.poly 0 h⁻¹)] m
  residual {p : Hy (V 4)} : Ev (|p 0| ≤ 0.65 ∧ rad (sp p) ≤ 0.225) →
    AllJetAt (.poly 0 h⁻¹) m (fun q =>
      let γ := phys 1 F
      Coord.ricci γ q + (3 : ℝ) • γ q) p
  fill_flip : Ev (∀ p ∈ Canvas.tube 0.65, pull (F (Yard.flip p)) (-eta 4) = F p)

  b_small : Gauge.Small .base (M ^ (0.435 : ℝ)) b (Canvas.tube 0.65)
  b_zero : Ev (b.map 0 = 0)
  b_flip : Ev (∀ p ∈ Canvas.tube 0.65,
    b.map (Yard.flip p) = Yard.flip (b.map p) ∧ b.scale (Yard.flip p) = b.scale p)
  b_diff {p : Hy (V 4)} : Ev (p ∈ Canvas.tube 0.65) →
    AllJetAt (.poly 0 M⁻¹) m (b.act (Yard.polar Yard.past) - F) p
  b_mark : Ev (∀ p : V 4, rad (sp p) = π / 2 → |p 0| ≤ 0.65 →
    b.scale p = 1 ∧ Yard.labMark (Yard.toDisk (b.map p)) = Outer.twist.mark p)

end Wave

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

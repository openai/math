module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloWardenWage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.RepairTheory

/-!
# Budget for quiet repair at a step

Basic header for the quiet repair and its use as first nomination.
We can certify very inexpensive widths even after the quiet patch.
The estimate uses station geometry budgets (annulus and fixed venue)
rather than the step solver.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open Ultra

variable [Request] [Design] [Forecast] [Block] [Zoom]

/-- A very cheap annual width. -/
def stipend (y : Slip) : ℝ :=
  y.x / (y.page.v 245 : ℝ) ^ 90

/-- Basic quiet budget at a step. -/
structure Foundation (y : Slip) (h : Hall K) (V : Cloth K)
    (raw : Hy (Cloth ℝ)) : Prop where
  stipend_pos : 0 < stipend y
  stipend_le : stipend y ≤ y.x
  regular : h.ann.Regular (stipend y)
  venue : UniformZ (stipend y) V
  wholesome (x) : Wholesome 1e-6 (V x)
  healthy (x) : Healthy (V x)
  paid : Paid (stipend y) h y.time V 4 (fun _ => repairK h.ann V)
  width : UniformZ (stipend y) (repairK h.ann V)
  toric (hl : h.lane = .main) (x) : AxK.ToricAt (repairK h.ann V) x
  gap : 1e6 * (y.oldX ^ 10)⁻¹ ≤ h.ann.a * h.ann.quiet / 3
  central (x) : |h.level x| ≤ h.ann.a * h.ann.quiet / 3 →
    repairK h.ann V x = h.ann.gCart x
  near : Near h y.oldX (fun _ => repairK h.ann V)
  models : Models (repairK h.ann V) raw
  price (hy : y.age = 0) (x) :
    Price (1.71 * y.f * y.page.K) (repairK h.ann V x - V x)
  drift : Drift V (fun _ => repairK h.ann V) (h.err / 100)
  err_price : Price 0 h.err
  err_tiny : h.err ≤ 1e-100

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden

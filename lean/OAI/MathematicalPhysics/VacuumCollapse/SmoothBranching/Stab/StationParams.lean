module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationStock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationScope
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CodeCalendarParam

/-!
# Station parameter laws

The exact parameters controlled on the generic station and the tickets.
See Va2 and Vp.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

set_option autoImplicit false
noncomputable section

open Ultra Cal

variable [Bench] [Scope] [Stock] [Device] [Program]

structure Parameters (s : Hy Station) (q : Hy Req) : Prop where
  period : Ev (Scope.P s = Device.fw.P * Real.log 2)
  scene : Ev (Scope.scene s = Scope.scene generic)
  damp : Ev (Scope.damp s = Scope.damp generic)
  cap : Ev (Scope.cap s = Scope.cap generic)
  east : Ev (Scope.east s = Scope.east generic)
  k : Ev (Scope.k s = q.h ^ (-Param.bStar))
  κ : Ev ((Scope.rates s).κ = Device.fw.κ)
  alpha1 : Ev ((Scope.rates s).α 0 = q.alpha1)
  alpha2 : Ev ((Scope.rates s).α 1 = (Scope.rates generic).α 1)
  spin : Ev ((Scope.rates s).ω = (Scope.rates generic).ω)
  valid : Ev ((Scope.rates s).Valid Param.invHalf)
  s_plan : Ev (|(Scope.rates s).s - Param.Splan| < (Param.S : ℝ)⁻¹)

class StockParams : Prop where
  bY : Ev (Device.fw.bY = Param.bY)
  rat : Ev (∃ a b : ℚ, (Scope.rates generic).α 1 = a ∧ (Scope.rates generic).ω = b)
  standard : Parameters generic baseReq
  ticket : ∀ q : Hy Req, IsTiny q → Parameters (factory q) q

lemma StockParams.work [StockParams] : Parameters working baseReq :=
  StockParams.ticket baseReq tiny_baseReq

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab

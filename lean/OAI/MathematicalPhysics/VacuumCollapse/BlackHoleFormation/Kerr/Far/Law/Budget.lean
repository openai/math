module
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law.WaveLaw
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Weight
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Cost

/-!
# Budgets for the far system
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law

set_option autoImplicit false
@[expose] public section
noncomputable section

open SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

variable (d : Drum) (P W A : Type)
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup A] [NormedSpace ℝ A]

variable {d P W A} (s : Law P W A)

/-- The four energy costs. -/
structure Costs (w : Wave d P W A) (N : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  u (l : Level) : FarCost w.u (farWeight l) true (l.order N) ε θ t
  v (l : Level) : FarCost (s.v w) (farWeight l) false (l.order N) ε θ t
  a (l : Level) : FarCost w.a (transportWeight l) false (l.order N) ε θ t
  deep (l : Level) : FarCost (s.deep w) (deepWeight l) false (l.order N) ε θ t

/-- Pointwise control of those connection components used in coefficients. -/
def Peak (w : Wave d P W A) (N : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop :=
  ∀ z : ∀ [UIdx], d.zone.Loc, Ev (z.val 0 ≤ t.val) → Ev (x z.val ≤ 1/8) →
    Jet.ZCap z (N - 15) θ (s.basic w) ε

/-- A pair of solutions and budgets, as used e.g. to deduce pointwise
bounds at lower order. The second solution is assumed tiny. Their
difference is bounded or tiny compared to ε (peak control here only
needs "bounded" in both cases). -/
structure Pair (w w' : Wave d P W A) (N : ℕ) (ε : Hy ℝ) (θ : Bool) (t : d.Time) : Prop where
  large : 1200 ≤ N
  pos : ∀ [UIdx], 0 < ε
  tiny : ε ≺₀ 1
  wall : d.tube.b d.top ≺₀ 1
  good : s.Good
  follows : s.Follows w t
  follows' : s.Follows w' t
  costs : s.Costs (w - w') N ε θ t
  costs' : s.Costs w' N 1 true t
  peak : s.Peak (w - w') N ε false t
  peak' : s.Peak w' N 1 true t
  param : (w - w').Param ε θ t
  param' : w'.Param 1 true t

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Far.Law

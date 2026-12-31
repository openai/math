module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.TablesAPI
public import OAI.Combinatorics.Langlands.Crossing.OPlan
public import OAI.Combinatorics.Langlands.Crossing.TwoOrders
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Promote
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Unstack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Joint
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Move

/-!
# Ordinary-player theorem
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Combinatorics.Langlands

open Filter Real
open scoped Ac Topology

theorem tables (op : Crossing.OPlanResult.{0}) (two : Crossing.TwoOrders.{0,0}) :
    Tables := by
  constructor
  intro _ _ _ _ _ _ w
  have plans := Overt.has_plans op w.t w.k
  exact {
    par_hi := Player.par_hi two
    par_lo := Player.par_lo
    move_click := fun y => Player.move_click two y
    stack_click := Overt.unstack plans
    split_click := fun m h => Overt.unstack plans m le_rfl
      (((joint_sim w _ _ _ _ m).left _).click h)
  }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

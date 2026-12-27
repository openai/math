module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.TestFocus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.JetPuff
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.Puff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.Trace.HeaderTrace

/-!
# Sensor compatibility of rows on any bead
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

open _root_.CategoryTheory CategoryTheory P2 Common.Hodge

variable {C : Context} {B : Bead C} (d : B.Day) (τ : ℕ)

theorem test_jetD (V : Primary) (v : Module.Dual ℚ_[d.p] (V.dR d.p)) (u)
    (r : Vapor.RepRow V B.lo B.hi τ B.hi v u) :
    C.R.TestF d.p d.n ((B.jetD V d.p τ).row v)
      ((d.beadView (plus V B.hi) τ).peer (d.beadView 1 τ)
        ((Γmap (d.watch.waft (.ins (.plus V) () B.hi) none (by simp) (d.moored τ) u)).app d.zero)) := by
  exact Trace.test_jetD d τ V v u r

theorem test_jetN (V : Primary) (v : V.dR d.p) (u)
    (r : Vapor.RepCol V B.lo B.hi τ B.hi v u) :
    C.R.TestF d.p d.n ((B.jetN V d.p τ).row (Module.Dual.eval ℚ_[d.p] _ v))
      ((d.beadView (minus V B.hi) τ).peer (d.beadView 1 τ)
        ((Γmap (d.watch.waft (.ins (.minus V) () B.hi) none (by simp) (d.moored τ) u)).app d.zero)) := by
  exact Trace.test_jetN d τ V v u r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

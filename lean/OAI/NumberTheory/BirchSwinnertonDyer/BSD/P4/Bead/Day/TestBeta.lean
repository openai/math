module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.TestFocus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WardBeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.Trace.HeaderTrace

/-!
# Sensor compatibility of beta on any bead
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

open _root_.CategoryTheory CategoryTheory P2 Common.Hodge

variable {C : Context} {B : Bead C} (d : B.Day)

theorem test_beta (V : Primary) (i : V.obj.ι) (τ) :
    C.R.TestF d.p d.n (B.beta V d.p i τ)
      ((d.beadView 1 τ).peer (d.beadView (plus V B.lo) τ)
        ((Γmap (d.watch.beta (d.cuts τ) () B.lo V i)).app d.zero)) := by
  exact Trace.test_beta d τ V i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

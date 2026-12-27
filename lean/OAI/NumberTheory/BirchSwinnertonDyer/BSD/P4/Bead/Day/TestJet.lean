module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.TestFocus
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day.Trace.HeaderTrace

/-!
# Sensor action on a bead for a jet given by a Brume
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory P2 Common.Hodge

variable {C : Context} {B : Bead C} (d : B.Day)

theorem test_jet (τ) (z : GJet d.p τ) (m : Brume d.p)
    (hz : Vapor.ofG d.p B.lo B.hi τ z = Vapor.of d.p B.lo B.hi τ m) :
    C.R.TestF d.p d.n (B.jet d.p τ z).coeHom (d.wispPeer τ m) := by
  exact Trace.test_jet d τ z m hz

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Day

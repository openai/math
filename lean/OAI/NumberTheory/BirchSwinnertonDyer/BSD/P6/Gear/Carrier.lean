module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear.Ampli
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Remiges.Remiges

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear

open _root_.CategoryTheory CategoryTheory P4
variable {C : Context} {s : Finset ℝ}

theorem carrier_ampli (hs : C.Zone s) :
    Nonempty (Ampli ((C.region s).base Motion.Place.cost) hs.air.p) := by
  exact Context.Covers.Remiges.conclusion hs
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Gear

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.HalyardFleet

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth P3.Vol

public theorem analytic_halyard (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S)
    {D : Type*} [Category* D] [Abelian D]
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ D) [H.Additive] :
    Halyard (analytic B S hs) H := by
  exact fleetHalyard B S hs H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.BasinBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Entry
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Up.UpSat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Concrete
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Paired.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Fleet.FleetArchive


public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

open _root_.CategoryTheory CategoryTheory BSD.Depth BSD.P3.Vol BSD.P3.Paired

noncomputable def analyticAdd (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Entries S ⥤+ Pair (EntCat (Ban ℂ B.R.P.up)) ℤ := by
  exact (shortFleet B S hs).register

abbrev analytic (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) :
    Entries S ⥤ Pair (EntCat (Ban ℂ B.R.P.up)) ℤ :=
  (analyticAdd B S hs).obj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

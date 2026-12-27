module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Halyard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant.HalyardImpl

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant
open _root_.CategoryTheory CategoryTheory Depth P3.Vol OpenPort

public theorem analyticY_halyard {B : Basin} (d : Datum B) (S : Finset Nat.Primes) (hs : Guarded S)
    {D : Type*} [Category* D] [Abelian D]
    (H : EntCat (Ban ℂ B.R.P.up) ⥤ D) [H.Additive] :
    Halyard (analyticY d S hs) H := by
  exact inkHalyard d S hs H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Invariant

module
import all OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.StarsBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.StarsBase
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPortWave
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slice.Face

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort
open _root_.CategoryTheory CategoryTheory Depth

public theorem stars_eq (B : Basin) (S : Finset Nat.Primes) (hs : Guarded S) (Y : Entries S) :
    stars B S hs Y = ((inlet B S hs).pmY_laws Y).toLaws.system ⋙ PMCat.entire _ := by
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort

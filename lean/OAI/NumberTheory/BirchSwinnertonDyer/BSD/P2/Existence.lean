module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.System
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Geo
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sample


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

public theorem exists_jetSystem {ι : Type}
    (u : Factorial) (P : ι → Pencil) (hgeom : ∀ i, (P i).IsGeom)
    (a : ι → ℚ) (ha : ∀ i, 0 < a i) :
    Nonempty (JetSystem u P a) := by
  exact jets_available u P hgeom a ha

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

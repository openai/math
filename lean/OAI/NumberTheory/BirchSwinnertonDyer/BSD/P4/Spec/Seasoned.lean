module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Calibration
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Thermo.Heat
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Furnace.Cook

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

public lemma seasoned (B : Basin) (S : Finset Nat.Primes)
    (I : Finset ℝ) (live : ↑I ⊆ B.model.axes) :
    (entry B S I live).Seasoned := by
  exact Furnace.cooked B S I live

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

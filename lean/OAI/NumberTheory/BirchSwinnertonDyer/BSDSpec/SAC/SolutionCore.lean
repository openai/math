module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACOrdinary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Theorem
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Contact
import OAI.NumberTheory.BirchSwinnertonDyer.LocalValues
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.ComparatorSACRefinements
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Middle
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Recovery
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Spectral.Zeta
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Synthetic.Frame

/-! Putting it together. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

open BSD


open P2.Synthetic

theorem solutionCore {u} (J : P2.Joint u) (hf : J.Full) :
    ∃ r : Tickets, Solution (stockOf J r) := by
  obtain ⟨r,hr⟩ := ordinary J hf
  let S : Systems J.W := fun n =>
    (exists_system zero_lt_one J.standard.hasLengths (by simpa using hf.sharp) (Fin n)).some
  have h := riemannRoch S hf.sharp
  refine ⟨r, {
    artin := Spectral.artin
    energy := Spectral.formula
    thresholds := thresholds
    kernels := Spectral.kernels
    sharp := sharp J.W (pairRules_both hf.sharp).1
    jets := hr
    entropy := entropyLaw J r
    sensors := sensorClosure J r
    localValues := localValues (sections_mk J.W J.standard)
    cohomology := ⟨_,_,cohomology S,h,refinements S,categorifies S,
      matchingFormulas S ⟨zero_lt_one,J.standard.hasLengths,by simpa using hf.sharp⟩,
      Spectral.zeta h, fun K _ _ _ =>
        ⟨Spectral.recovery h K,Spectral.isolation h K⟩⟩
  }⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC

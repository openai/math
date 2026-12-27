module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.World
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Joint.Full.Construct
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exists


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

public theorem exists_world (b : ℝ) (hb : 0 < b) :
    ∃ R : Realization, R.World ∧ R.b = b := by
    let u : Factorial := ⟨Ultrafilter.of Filter.atTop, Ultrafilter.of_le _⟩
    obtain ⟨_,h⟩ := exists_joint u
    obtain ⟨R,w,e,-⟩ := h.exists_realization b hb
    exact ⟨R,w,e⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

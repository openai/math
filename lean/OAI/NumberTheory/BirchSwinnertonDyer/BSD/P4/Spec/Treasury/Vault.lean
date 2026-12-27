module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.Moorings
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Compass
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Treasury
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Chest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury.Circle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.RawResults

/-!
# Both punctured volumes

Jointly for our machine; obtain finiteness from the central comparison.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury

open BSDSpec.Ports P6.SampleSpec

public theorem volumes (B : Basin) :
    Volumes (machine B) pantry (AnchorImpl.moorings B) compass := by
  refine ⟨atlas, rfl, rfl, fun A h => ?_, circle⟩
  have := Relative.sha_finite h.av
  exact bloch h.av B

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Treasury

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ports.Anchors
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Pantry
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.AnchorImpl.AnchorsImpl

/-!
# Betti anchoring
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
open Common BSDSpec.Ports

public theorem pinned_path (Y : GS ℚ) [Y.IsSemiAV] :
    ∃ b : BSDSpec.Ports.Betti (menu.repr Y.cof) menu.j Y.spec,
      ∀ v t, b.path v t = Y.expOver ℂ (t • Y.perZ v) := by
  exact ⟨AnchorImpl.betti Y, AnchorImpl.betti_path Y⟩

public theorem pins_betti (Y : GS ℚ) [Y.IsSemiAV] :
    PinsBetti (menu.repr Y.cof) menu.j Y.spec := by
  obtain ⟨b, _⟩ := pinned_path Y
  exact ⟨b⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

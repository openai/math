module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskeringTask
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskerExist
import OAI.NumberTheory.BSD.RADCOM.Cat.Builder.WhiskerTensor

/-!
# Whiskering service
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Builder

theorem whiskering_available : Whiskering.Available where
  hasExtension h r := by
    obtain ⟨l⟩ := h.exists_lift
    exact l.hasExtension r

end OAI.NumberTheory.BSD.RADCOM.Builder

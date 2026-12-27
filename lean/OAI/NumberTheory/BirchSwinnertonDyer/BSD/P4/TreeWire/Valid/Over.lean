module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Verified

/-!
# Support of the Wide system of a wire
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

open P2 SharedCat
namespace TreeWire.Valid

variable {C : Context} {X : TreeWire C}

/-- Splittings can be chosen with support. -/
theorem exists_frame (h : X.Valid) :
    ∃ F : X.wide.Frame, F.Over (C.inBlock X.support) := by
  exact h.exists_supported_frame

theorem over (h : X.Valid) : X.wide.Over (C.inBlock X.support) :=
  h.exists_frame.choose_spec.obj

end TreeWire.Valid
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

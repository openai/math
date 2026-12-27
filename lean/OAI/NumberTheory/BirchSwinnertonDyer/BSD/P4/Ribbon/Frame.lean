module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Wide
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wide.Over
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Sys
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Studio.Studio
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.TreeWire.Valid.Over

/-!
# Splittings on ribbons

We choose once and for all concrete integral splittings for the
concatenation, bump, and detection tests on sections and bands.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

/-- Chosen splittings on the ribbon. -/
noncomputable def frame (r : Ribbon) (C : Context) : (r.wide C).Frame := by
  exact Studio.compile r (r.wide C) (r.isSplit C)

variable {r : Ribbon} {C : Context}

/-- The operations and chosen splittings are supported at the
spread of the ribbon footprint. -/
theorem Valid.frame_over (hr : r.Valid C) :
    (r.frame C).Over (C.inBlock (r.axes C)) := by
  exact Studio.compile_over (r:=r) (X:=r.wide C) hr.wire.exists_frame (r.isSplit C)

theorem Valid.wide_over (hr : r.Valid C) : (r.wide C).Over (C.inBlock (r.axes C)) :=
  hr.frame_over.obj

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon

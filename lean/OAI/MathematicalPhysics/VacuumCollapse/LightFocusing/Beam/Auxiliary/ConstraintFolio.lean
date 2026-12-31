module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Background
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Day

/-! # The initial slice in packed form -/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching
open Birth

variable {Y : Mfd 3} [Pack Y]

def folio (a : Auxiliary Y) (D : Set Y) : Folio Y :=
  ⟨Coord.sliceData a.G 0, (fun z => a.f (tx 0 z.1) z.2), D⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

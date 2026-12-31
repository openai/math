module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriCylinderAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.StampAPI
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Backdrop.KerrScriQuadAPI
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Cylinder
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Ends
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Quad

/-!
# Assembly of scri results for optics and Bondi marking
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main

set_option autoImplicit false

open BlackHoleFormation BlackHoleFormation.Kerr.Scri

public theorem scriOptics : Backdrop.ScriAPI := cylinderAPI

public theorem scriQuad : Backdrop.ScriQuadAPI := quadAPI

public theorem scriMarking : StampAPI where
  mark := by
    obtain ⟨D₀,h⟩ := early_half
    refine ⟨D₀, late_half.mono (fun d hd D T f g hD hT hf he hl =>
      stampable_two ((h hD hT hf).congr he) (hd.1.congr hl) (CutLimit.congr hd.2 hl))⟩

attribute [scoped instance] scriOptics scriQuad scriMarking

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Assembly.Main

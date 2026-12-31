module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G.Currency
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Score.Raw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DSL.Rule

/-!
# More vocabulary for using the transition waves

Parameters to conduct and audit eliminations that use this packet.
The recipe proper is `Maker`. Here we allow displacement in a seed,
and supply actual ruling and optical data and receipts.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Ultra ZoomCalc

variable [Request] [Design] [Forecast] [E.Size]

class Office where
  /-- Rulings used when the packet is a guest. -/
  geo [Zoom] (i : Issue) : Fin seats → DSL.Ruling
  /-- For region closure tests, root to child. -/
  move [Zoom] (i : Issue) : K4 → K4 → Prop
  /-- For checking other packet motions through this packet, as a function
  of point and nominal heading parameter. -/
  eye [Zoom] (i : Issue) : K4 → K → Set K4
  /-- Recipe with displacement in time and rotation. -/
  single [Zoom] (i : Issue) (t z : K) : Crown.Single (dim i.menu) seats
  /-- Seed-independent elimination data with admission and guards. -/
  pilot [Zoom] (i : Issue) : Score.Pilot (Fin (dim i.menu))
  /-- Ingredients with momentum arguments (for optical equations). -/
  haze [Zoom] (i : Issue) : Set OH

def Issue.receipt [Office] [Zoom] (i : Issue) (t z : K) : Score.Receipt (Fin (dim i.menu)) :=
  ⟨Office.pilot i, (Office.single i t z).play, fun s => s = (Office.single i t z).play⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.G

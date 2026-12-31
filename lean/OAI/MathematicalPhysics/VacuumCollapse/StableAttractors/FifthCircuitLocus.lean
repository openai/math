module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamScene

/-!
# Equipment neighborhoods

Regions sufficient for locality of the strong (comparison) source and
of the bus. We include the *whole* step with all outgoing legs, e.g.
for a relay delivering a weak input to a detector this includes the
region of that wire up to the cut before the detector.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

/-- Step relevant to comparison-source computation. -/
def Fifth.Gate.Pumped (g : Fifth.Gate) : Prop :=
  g.zone = .bank ∨ ∃ a ∈ g.ins, (g.consumes a).strong = true

namespace Ep

open Fifth
variable [Epoch]

/-- Union of the step views over specified gates and all epochs. -/
def gateViews (p : Gate → Prop) : View K (X 4) :=
  ⟨fun x => ∃ g : ℋ Gate, OnBoard g ∧ Ev (p g) ∧
      ∃ i : ℋ ℤ, (rootView (.gate g.addr) i).has x, fun _ => 1⟩

/-- Union over all banks and any gates consuming strong pumps. -/
def strongView : View K (X 4) :=
  gateViews Gate.Pumped

/-- Union over bank, DAC and bus gates. -/
def busView : View K (X 4) :=
  gateViews fun g => g.zone.Sub .bus

end Ep

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

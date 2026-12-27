module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Region
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.Stage
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers.Fuse

/-!
# Movement action on the carrier summand

The carrier inclusion into the reference unit is stable under the mask
action. This determines an action on the carrier. No equivariance is
claimed here for the choice of projector onto the carrier.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers
open _root_.CategoryTheory CategoryTheory P6.Motion

variable {C : Context} {R : Ray C.R.W.arch} {s : Finset ℝ}
variable (h : C.Covers R.G s)

def wire : R.Wire h.zone.air :=
  (R.plain _).transfer (R.unit _) h.zone.air.plainD.inclusion h.zone.air.plainD.projection

lemma wire_unique {v : R.Wire h.zone.air} (hv : R.Inside v) :
    h.wire = v :=
  Bimod.Square.transfer_of_in hv (Log.Proj.inclusion_projection _)

lemma wire_inside : R.Inside h.wire := by
  exact h.wire_unique h.fuseWire_inside ▸ h.fuseWire_inside

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.Covers

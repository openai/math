module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Door
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach.Stage
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.EdgeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Beacon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RenderWitness

/-!
# The anchor

This fixes the reference doors at the anchor end and the alignment
of one of them with the edge section. Safe at the *other* end too in
the sense that our returning vessels can use exactly this cap to test
attachment at both lids; this greatly economizes tracking of the
crease case. Cf. Ak, Id.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

set_option autoImplicit false

@[expose] public section
noncomputable section

open Cyl Geometry World

structure Anchors (z : Cal.Zone) (a : Cal.Root) (f : Front) : Prop where
  door : @FrontValid f z.θ.W (met a.g)
  strict : StrictEdge (ge a.g) rim stop z.θ.G
  section_eq (x) : rad x = 1 →
    f.r x = (edge (ge a.g) rim stop).r f.P.T x
  clearance : z.crease = true →
    Clearance (ge a.g) (edge (ge a.g) rim stop).gap a.y
  wards : Wards a.g

def Anchored (z : Cal.Zone) (a : Cal.Root) : Prop :=
  ∃ f, Anchors z a f

class FrontOK [Setup] [f : Front] : Prop where
  valid : Anchors Setup.z Setup.anchor f

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Attach

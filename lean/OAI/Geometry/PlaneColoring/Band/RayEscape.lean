module

public import OAI.Geometry.PlaneColoring.Angular.AdjacentCellEscape
public import OAI.Geometry.PlaneColoring.Band.Link

/-! Signature for escape along edge rays. -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Pipes Book Angular

variable {H : Cover} {s : Score H} {d : Tree}

def raySig (A : Atlas) (_k : Link) (x : RayId) (side : Bool) : Tone × Tone :=
  (tone ((A.ray x).q false) side, tone ((A.ray x).q true) side)

variable [Sound] [Census s] [SweepHypotheses s]
variable (A : Atlas) [A.Correct] [A.Good s]

theorem raySig_regular (p : PreferredFrames d s) (w : RayId → Wants) :
    (edgeSetup A p w).SigRegular (raySig A) := by
  intro c
  change RegularKey s c.e.f.rev (fun a => raySig A _ (A.rid c.e a))
  unfold raySig
  simp only [Atlas.ray_rid, Edge.q_ray]
  exact ((regular_single _ (c.e.rev false)).map Signed.tone).pair
    ((regular_single _ (c.e.rev true)).map Signed.tone)

end OAI.Geometry.PlaneColoring.Band

module

public import OAI.Geometry.PlaneColoring.Angular.Setup.Rules
public import OAI.Geometry.PlaneColoring.Band.Link

/-!
# A choice of frames for serial sweeps

We can build the serial graph using tones in the two port frames, but
can also build it directly using tones as read off from the ray (in
coordinates shared between all contexts for this spine). This is
useful to share work across contexts.

We will use exactly the same angular rules. To interface this setup's
reachability with serial arcs and the rules used elsewhere, we only
need that the two setups' `Serial` predicates agree (definitional).
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)
variable [Sound] [Census s] [A.Correct] [A.Good s]

def spineSetup : Setup s Link RayId EdgeMark :=
  { edgeSetup A p w with
    view := fun c j => c.e.v (edgeSide j)
    rev := fun _ _ => false
    pipe := fun _ j x => (A.ray x).q (edgeSide j)
    ty_ok := fun c j _ => by
      change c.k.sp.ty _ = (c.e.v (edgeSide j)).ty
      rw [Edge.ty, c.linked.sp]
    rev_ok := fun c j _ => by
      change false = xor (c.e.v _).f.rev c.e.f.rev
      rw [Edge.rev]
      simp
    pipe_ok := fun c j a _ => by
      change (A.ray (A.rid c.e a)).q _ = _
      rw [Atlas.ray_rid, Edge.q_ray] }

local notation "E" => edgeSetup A p w
local notation "R" => spineSetup A p w

theorem spine_reach [SweepHypotheses s] (k : Link) (col : Column RayId) (r : SArc RayId) (fwd : Bool) :
    (E).Serial k col r →
    (R).SReach k col fwd ((R).skey k r (!fwd)) :=
  (R).serial_reach k col r fwd

theorem spine_step (k : Link) (col : Column RayId) (fwd : Bool) (y : SKey) :
    (R).SReach k col fwd y →
    ∃ r,
      (E).Serial k col r ∧
      (R).skey k r fwd = y ∧
      (¬ r.seed →
        (R).skey k r (!fwd) ≠ y ∧
        (R).sμ k col fwd ((R).skey k r (!fwd)) < (R).sμ k col fwd y ∧
        (R).SReach k col fwd ((R).skey k r (!fwd))) :=
  (R).sreach_step k col fwd y

end OAI.Geometry.PlaneColoring.Band

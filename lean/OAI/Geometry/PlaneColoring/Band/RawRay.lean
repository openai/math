module

public import OAI.Geometry.PlaneColoring.Band.Link
public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node

/-!
# Each ray of an active edge, in spine coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)
variable [Sound] [Census s] [A.Correct] [A.Good s]

theorem ray_legal (k : Link) (x : RayId) (r : Bool) :
    (edgeSetup A p w).Sym k x →
    ((A.ray x).q r).valid = true ∧
    ((A.ray x).q r).ty = k.sp.ty r ∧
    (k.port r).g.stab (k.sp.ty r) = true := by
  intro h
  obtain ⟨e, a, he, rfl⟩ := edge_sym_iff.mp h
  rw [Atlas.ray_rid, Edge.q_ray, ← he.sp, ← Edge.ty]
  exact ⟨View.pipe_valid .., View.pipe_ty .., (he.docks r).stab⟩

/-- Direct counterpart to the normalized `Projections.pair_node`.
Includes a static test in spine frame too, useful as a first filter. -/
theorem pair_port [d.Good] (k : Link) (x : RayId) (δ : GapI) (y : RayId) (r : Bool) :
    (edgeSetup A p w).Pair k x δ y →
    A.pairOk ⟨(A.ray x).q r, δ, (A.ray y).q r⟩ ∧
    p.node.Pair (k.port r).i (portPipe A k r x) ((k.port r).g.gap δ) (portPipe A k r y) := by
  intro h
  obtain ⟨e, a, b, he, rfl, rfl, rfl⟩ := edge_pair_iff.mp h
  have hg := (e.v r).gap_of_rev_eq (e.v false) (e.rev r) a b
  constructor
  · rw [← hg, Atlas.ray_rid, Atlas.ray_rid, Edge.q_ray, Edge.q_ray]
    exact A.pair ..
  refine PreferredFrames.node_pair.mpr ⟨_, a, b, (he.docks r).fit, (he.pipe r a).symm, ?_, (he.pipe r b).symm⟩
  rw [PreferredFrames.docks.dst, View.gap_turn, hg]

end OAI.Geometry.PlaneColoring.Band

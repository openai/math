module

public import OAI.Geometry.PlaneColoring.Angular.Zones
public import OAI.Geometry.PlaneColoring.Band.Link
public import OAI.Geometry.PlaneColoring.Band.PreferredFrames.Node

/-! Smaller challenges for single-symbol demands (link losses). -/

@[expose] public section
noncomputable section

namespace OAI.Geometry.PlaneColoring.Angular.Setup
open Pipes Book

variable {K A M : Type} {H : Cover} {s : Score H} (w : Setup s K A M)

theorem ask_zone (k : K) (z : Zone) :
    w.Has k → ∃ x, w.Sym k x ∧ (w.validZone k z → w.zone k x = z) := by
  rintro ⟨c, rfl⟩
  by_cases hz : w.validZone (w.key c) z
  · obtain ⟨a, h⟩ := w.exists_zone _ _ hz
    exact ⟨_, ⟨c, a, rfl, rfl⟩, fun _ => h⟩
  · exact ⟨_, ⟨c, 0, rfl, rfl⟩, fun h => (hz h).elim⟩

theorem ask_mark (k : K) (m : M) :
    w.Has k → ∃ x, w.Sym k x ∧ (w.mark k m → w.hit k m x) := by
  rintro ⟨c, rfl⟩
  by_cases hm : w.mark (w.key c) m
  · obtain ⟨a, h, _⟩ := w.mark_ok _ _ hm
    exact ⟨_, ⟨c, a, rfl, rfl⟩, fun _ => h⟩
  · exact ⟨_, ⟨c, 0, rfl, rfl⟩, fun h => (hm h).elim⟩

end OAI.Geometry.PlaneColoring.Angular.Setup

namespace OAI.Geometry.PlaneColoring.Band
open Book Pipes Angular

variable {H : Cover} {s : Score H} {d : Tree}
variable (A : Atlas) (p : PreferredFrames d s) (w : RayId → Wants)
variable [Sound] [Census s] [A.Correct] [A.Good s] [d.Good]

/-- Like `ask_mark` at an endpoint; also give the matching pipe q in
the node's coordinates. -/
theorem ask_hit (k : Link) (r : Bool) (m : Mark) :
    (edgeSetup A p w).Has k →
    ∃ y q, (edgeSetup A p w).Sym k y ∧
      p.node.Pair (k.port r).i ((k.port r).g.q (k.sp.pivot r))
        ((k.port r).g.gap ((A.ray y).gap r)) q ∧
      p.node.Sym (k.port r).i q ∧
      q.valid ∧ q.ty = d.ty (k.port r).i ∧
      (A.ray y).q r = (k.port r).g.inv.q q ∧
      (d.mark (k.port r).i m → d.hit m q) := by
  intro hk
  obtain ⟨y, hy, hm⟩ := Angular.Setup.ask_mark _ _ ⟨false, 0, r, m⟩ hk
  obtain ⟨e, a, h, rfl⟩ := edge_sym_iff.mp hy
  have hd := h.docks r
  refine ⟨_, hd.dst.pipe a, hy, ?_, ?_, hd.dst.pipe_valid _, ?_, ?_, ?_⟩
  · refine PreferredFrames.node_pair.mpr ⟨_, e.angle r, a, hd.fit, ?_, ?_, rfl⟩
    · rw [PreferredFrames.docks.dst, View.pipe_turn, Edge.pipe, h.sp]
    · rw [PreferredFrames.docks.dst, View.gap_turn, Atlas.ray_rid, Edge.gap_ray]
  · exact PreferredFrames.node_sym.mpr ⟨_, a, hd.fit, rfl⟩
  · exact (View.pipe_ty ..).trans hd.fit.ty.symm
  · have he : hd.dst.delta (e.v r) = (k.port r).g.inv := by
      apply Sound.frame_inj (View.valid_delta ..) (Sound.valid_inv _)
      rw [← hd.dst_delta]
      simp [View.frame_delta]
    rw [Atlas.ray_rid, Edge.q_ray, ← he]
    exact (View.pipe_delta _ _ hd.dst_x _).symm
  · rw [← h.pipe]
    exact hm

end OAI.Geometry.PlaneColoring.Band

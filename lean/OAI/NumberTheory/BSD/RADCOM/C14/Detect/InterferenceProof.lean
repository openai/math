module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Optics
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Literal
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Walls
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Shorten
public import OAI.NumberTheory.BSD.RADCOM.Mix.Marker
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Grating
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.WallBoundary
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Fringe
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic

/-!
# Interference

The final shortening, acting on the plane, decomposes according
to graph packets. Compatibility with jet shortening, by testing
on graph packets. Thus the image of jet packet by a summand is
supported both on the corresponding graph and on the jet
(within the shortened plane). Hence it is supported at the
corresponding point on the head. Thus a lens.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Sheet Mix

variable [BackAPI] [PacketAPI] [LitMult.Arithmetic]
variable [Kernel] [Coh.HWallsAPI] [WallDetTheory]

namespace Optics.Valid

variable {T : Tower} [T.Laws] [T.CoreBridge] {W : Coh} [W.Coords]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
    {o : Optics} (ok : o.Valid)

include ok

theorem fringe (u t : T.E.dyadic) {b} (hc : o.crowd < b) (hg : o.g < b) :
    Fringe ((o.finalStep t).short M plane (o.planeQ b))
      (fun i => (o.graph u t i).packet M plane (o.planeQ b)) := by
  have good := ok.plane_ok (a := a) (ok.crowd_nonneg.trans_lt hc)
  refine ⟨?_, fun i => ?_⟩
  · rw [Step.src_short]
    exact Step.span M plane_slots good ok.graph_step (ok.graph_fits hc)
      (fun _ j ne => ⟨o.along j, o.line_sep ne, o.line_null j⟩)
      o.singular
  rw [← Step.packet_eq M ok.final_plane (ok.final_plane_fits hg)]
  refine Step.close M good (ok.graph_step i) (fun r hr lt => ?_)
  let := o.siblings_nonempty i
  exact Step.product M ok.final_plane (ok.final_plane_fits hg)
    (o.shallow_step hr) (fun _ => ok.graph_step _)
    (o.transverse u t i r) (ok.many_hit u t i lt)
    (o.pd_shallow hc u t i lt)

/-- In the detector width. -/
theorem fringe_b (u t : T.E.dyadic) :
    Fringe ((o.finalStep t).short M plane (o.planeQ o.b))
      (fun i => (o.graph u t i).packet M plane (o.planeQ o.b)) :=
  ok.fringe M u t (by linarith [ok.room, ok.g_pos, ok.h_pos]) ok.g_lt_b

/-- Main packet inclusion. -/
theorem spot (u t g : T.E.dyadic) (i : o.Arm) :
    (piece ((o.finalStep t).short M plane (o.planeQ o.b))
      (fun j => (o.graph u t j).packet M plane (o.planeQ o.b)) i).map
      ((o.jetStep g).packet M plane (o.planeQ o.b)) ≤
    (o.headStep (u + o.ray i • (t+g))).packet M plane (o.planeQ (o.b-o.g)) := by
  have hc : o.crowd < o.b-o.g-o.h := by linarith [ok.room, ok.h_pos]
  have hj : o.h < o.b-o.g := by linarith [ok.crowd_nonneg]
  have hc' : o.crowd < o.b-o.h := by linarith [ok.g_pos]
  have hc'' : o.crowd < o.b-o.g := by linarith [ok.h_pos]
  have hf := ok.final_plane_fits (a := a) (t := t) ok.g_lt_b
  have js := ok.jet_plane_fits (a := a) (u := g) ok.h_lt_b
  have jt := ok.jet_plane_fits (a := a) (u := g) hj
  have P := ok.fringe_b M u t
  -- Walls: head step; graph and jet steps in the shortened plane.
  refine Step.rectangle M ok.head_plane
    (ok.head_plane_fits (ok.h_pos.trans hj)) ?_
    (o.pair_ind u t g i) (ok.pair_hit u t g i) ?_ ?_
  · rintro (_|_)
    · exact ok.graph_step i
    · exact ok.jet_plane
  · rw [Fintype.sum_bool]
    simp only [pairSteps]
    exact jt.trans (by rw [plane_sub_jet]; exact ok.graph_fits hc i)
  rintro (_|_) <;> simp only [pairSteps]
  · -- Graph support from the range.
    refine ((Arr.map_le_im ..).trans (P.range i)).trans ?_
    rw [← o.plane_sub_final _ t]
    exact Step.map_packet M ok.final_plane (ok.graph_step i) hf
      (by rw [plane_sub_final]; exact ok.graph_fits hc'' i)
  -- Jet support by naturality with jet shortening.
  rw [Step.packet_eq M ok.jet_plane js, Step.packet_eq M ok.jet_plane jt]
  have P' := ok.fringe M u t hc' (by linarith)
  refine P.map_ker P' ?_ ?_ ?_ ?_ i
  · exact ⟨by simp, by simp [plane_sub_jet]⟩
  · exact ⟨by simp [plane_sub_final],
      by simp only [Step.tgt_short, plane_sub_jet, plane_sub_final]
         rw [sub_right_comm]⟩
  · have comm := Step.comm M ok.final_plane ok.jet_plane hf
      (by rw [plane_sub_final]; exact jt)
    rw [plane_sub_jet, plane_sub_final] at comm
    exact comm
  · intro j
    rw [← o.plane_sub_jet _ g]
    exact Step.map_packet M ok.jet_plane (ok.graph_step j) js
      (by rw [plane_sub_jet]; exact ok.graph_fits hc' j)

variable [MarkerAPI] [Coh.JetShortenAPI]

theorem ready : o.Ready M where
  header := ok.V_eq M
  patch_eq := ok.patch_agree M
  cost _ := pureFrame.cost M y_color ok.b_pos _ _
  good site := by
    refine ⟨ok.V_register M, fun _ => M.dualPacket_le ..,
      ok.Y_register M, fun _ => ok.reg_jet M _,
      fun _ => (ok.rank_jet M _).le, fun _ => M.dualPacket_le .., ?_⟩
    intro u t
    simp only [lens]
    have P := ok.fringe_b M (site u) (site t)
    have hi := ok.final_fits (a := a) (t := site t) ok.g_lt_b
    have ht := pureFrame.ok (a := a) y_color (sub_pos.mpr ok.g_lt_b)
    -- Type equivalences.
    have src : ((o.finalStep (site t)).short M plane (o.planeQ o.b)).src =
        W.H (o.V M) * W.H (o.Y M) := by
      rw [Step.src_short, planeQ, Mix.H, M.obj_add v_y_apart ok.head_ok hi.ok,
        W.H_mul]
    have tgt : ((o.finalStep (site t)).short M plane (o.planeQ o.b)).tgt =
        W.H (o.V M) * M.H yFrame (low (o.b-o.g)) := by
      rw [Step.tgt_short, plane_sub_final, planeQ, Mix.H,
        M.obj_add v_y_apart ok.head_ok ht, W.H_mul]
    refine ⟨M.H yFrame (low (o.b-o.g)),
      (o.finalStep (site t)).short M yFrame o.foot,
      piece ((o.finalStep (site t)).short M plane (o.planeQ o.b))
        (fun i => (o.graph (site u) (site t) i).packet M plane (o.planeQ o.b)),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨Step.src_short ..,
        by rw [Step.tgt_short, final_dec, pureFrame.q_sub]⟩
    · exact (Step.packet_eq M ok.final_step hi).symm.le
    · rw [← src, ← tgt]
      exact P.typed
    · rw [← src, ← tgt, P.sum]
      exact Step.short_tensor M v_y_apart ok.head_ok ok.final_step hi
    · intro i g
      rw [map_add, map_zsmul, map_add]
      have s := ok.spot M (site u) (site t) (site g) i
      have pj :
          (o.jetStep (site g)).packet M plane (o.planeQ o.b) =
            (W.H (o.V M)).full * o.jet M (site g) :=
        M.packets.dualPacket_add_right v_y_apart ok.head_ok hi.ok y_row
      have ph (v) :
          (o.headStep v).packet M plane (o.planeQ (o.b-o.g)) =
            o.patch M v * (M.H yFrame (low (o.b-o.g))).full :=
        M.packets.dualPacket_add_left v_y_apart ok.head_ok ht v_row
      rw [pj, ph] at s
      exact s

end Optics.Valid

public theorem interference [MarkerAPI] [Coh.JetShortenAPI] :
    Interference where
  ready M _ _ _ _ ok := ok.ready M

end OAI.NumberTheory.BSD.RADCOM.C14.Detect

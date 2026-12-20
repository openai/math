module

public import OAI.NumberTheory.EllipticRank.FineBooth.Run
public import OAI.NumberTheory.RankCircuits.Dynamo.Stage

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace Film
open NSA hiding Solo
open Growth ScaleSeq Arena Harp Hearth Tally Dynamo

set_option synthInstance.maxSize 4096
variable {z : Archive}

open Zoom

def solo (r : Row) (u : Solo) (x : (V z).Pt) :=
  run (.one r u.time) x u.site

open Classical in
def advance (i : Marker) (c : Cmd) (x : (V z).Pt) :=
  if c.Pulse then
    (cost z (.pulse c.row c.time i)).prox .unary
      (fun _ => run (.one c.row c.time) x final.terminal)
  else
    (solo c.row c.duo.a x).seg (solo c.row c.duo.b x) (S.res' c.duo.ratio (by trop))

@[rich] theorem rich_advance {I : NSA.Obj.{3}}
    {a : I → Marker} {c : I → Cmd} {x : I → (V z).Pt}
    (l : Petit a) (k : Petit c) (hx : Richly x) :
    Richly (fun i => advance (a i) (c i) (x i)) := by
  unfold advance solo
  rich

@[legal] theorem legal_advance : Legal (@advance z) := by unfold advance solo; legal

variable (i : Marker) (c : Cmd) (x y : (V z).Pt)

theorem advance_box {b} (p : 0 ≤ b) (h : x.box b) : (advance i c x).box b := by
  unfold advance
  split
  · exact (Loss.stable _ _).box _ (fun _ => run_box _ _ _ p h)
  exact (run_box _ _ _ p h).seg (run_box _ _ _ p h) _

theorem advance_d : (advance i c x).d (advance i c y) ≤ x.d y := by
  unfold advance Scale.res'
  split
  · refine ((Loss.stable _ _).d _ _).trans ?_
    rw [Weights.E_const]
    exact run_d ..
  have p : 0 ≤ S.res c.duo.ratio := by rtrop
  have q : S.res c.duo.ratio ≤ 1 := by rtrop
  refine (Pt.d_seg_diag _ _ _ _ p q).trans ?_
  have h u : (solo c.row u x).d (solo c.row u y) ≤ x.d y := run_d ..
  cash [h c.duo.a,h c.duo.b]

theorem shift_advance (s : Shift z) :
    s.act (advance i c x) = advance i c (s.act x) := by
  unfold advance solo
  split
  · simp only [shift_prox,shift_run]
  rw [Arena.Obj.Iso.map_seg,shift_run,shift_run]

theorem down_advance [z.Ukulele] (p : x.Fits topS) :
    down (advance i c x) = z.harp.advance i c (down x) := by
  unfold advance Instrument.advance
  split
  · unfold Instrument.pulse Instrument.stage
    rw [down_prox _ _ _ (fun _ => run_fits _ _ _ p)]
    simp only [down_run _ x p]
  unfold solo Instrument.duoseg Instrument.single Scale.res'
  rw [down.seg (run_fits _ _ _ p) (run_fits _ _ _ p)
      (tracks_res (by trop : topS ≤ S) (by trop : topS.Mod c.duo.ratio)),
    down_run _ x p,down_run _ x p]

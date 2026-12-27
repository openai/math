module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Station
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FrameG
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WCuts
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense.SensorFrame

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat LegTwist

variable {C : Context} (W : WX C)
variable (s : W.Probe) (i j : W.I)

@[simp] theorem tw_pinCut (p : Cut W.P) :
    (s.tw W.dial).cut (pinCut i p) =
      STw.ordPin s.p i ⟨p.val s.i,p.prop s.i⟩ := by
  apply Subtype.ext
  change STw.ofTT s.p ((unary i p.val : W.T).eval s.i) = _
  rw [eval_unary, STw.ofTT_unary]; rfl

@[simp] theorem tw_legCut (l : Cut W.L) :
    (s.tw W.dial).cut (legCut i l) =
      legCut i ⟨l.val s.i,l.prop s.i⟩ := by
  apply Subtype.ext
  change STw.ofTT s.p ((oneLeg i l.val : W.T).eval s.i) = _
  rw [eval_oneLeg, STw.ofTT_oneLeg]; rfl

@[simp] theorem tw_edgeCut (e : Cut W.S) :
    (s.tw W.dial).cut (edgeCut i j e) =
      edgeCut i j ⟨e.val s.i,e.prop s.i⟩ := by
  apply Subtype.ext
  change STw.ofTT s.p ((pair i j e.val : W.T).eval s.i) = _
  rw [eval_pair, STw.ofTT_pair]; rfl

theorem tw_forestMap (leg : Bool) :
    ForestMap (Mark leg) (Edge W.edgeRule)
      (Mark leg) (Edge fun e => e.val.Capped)
      (.refl W.I) (s.tw W.dial).cut where
  mark m := by
    cases m with
    | pin _ => rw [tw_pinCut, STw.ordPin_apply]; exact .pin _
    | leg _ h => rw [tw_legCut]; exact .leg _ h
  edge m := by
    cases m with
    | seam _ h => rw [tw_edgeCut]; exact .seam _ (Ctrl.Capped.eval h _)

variable {W}
variable {w : W.α → Wrd W.I} {ps : List (Cut W.T)} {leg : Bool}

theorem Forest.probe (h : W.Forest leg ps) :
    LegTwist.Forest leg (fun e => e.val.Capped) (s.cuts W.dial ps) :=
  h.map (W.tw_forestMap s leg)

theorem Forest.reg_probe (h : W.Forest leg ps) (x : Wrd W.I) :
    QSlot.Regular (s.sense.X x) (s.cuts W.dial ps) := by
  exact s.sense.regular_forest x (h.probe s)

theorem Loose.slot (h : W.Loose (.clear _) leg) (hw : W.Valid w)
    (hf : W.Forest leg ps) :
    W.station.Slot ps w :=
  ⟨hw,h.regular hw hf,fun _ => hf.reg_probe _ _⟩

theorem Loose.solid (h : W.Loose (.clear _) leg) {x : W.Tray}
    (hw : W.Valid x.w) (hf : W.Forest leg x.ps) :
    x.Solid :=
  h.slot hw hf

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

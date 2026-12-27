module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft.Link
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Two.UnitWeft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WeftCoherence

/-!
# Step coherence and unit laws after descending
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb
open P2 Log

variable {C : Context} {g : Glass C.R} {V W : WX C} {s : V.Step W}
variable {L M : V.Limb} {L' M' : W.Limb}
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : V.Tray}
variable {x' : L'.wx.Tray} {y' : M'.wx.Tray} {z' : W.Tray}

theorem QWeft.pt_step
    (f : s.Link L L') (l : s.Link M M')
    (w : QWeft L M g x y z) (k : QWeft L' M' g x' y' z')
    (ex : f.step.MatchTray x x') (ey : l.step.MatchTray y y') (ez : s.MatchTray z z')
    (pair : ∀ i a b a' b', HEq a a' → HEq b b' →
      HEq (w.pair (s.r i) (a,b)) (k.pair i (a',b')))
    (p : Pt (x.slotG g)) (q : Pt (y.slotG g)) :
    (s.slotTxnG w.final_blank k.final_blank ez).pt (w.stack.pt p q) =
      k.stack.pt ((f.step.slotTxnG w.left_blank k.left_blank ex).pt p)
        ((l.step.slotTxnG w.right_blank k.right_blank ey).pt q) := by
  have F := (s.slotTxnG w.final_blank k.final_blank ez).flow s.rays
  refine w.left_blank.eq_slot k.final_blank ((w.flow_right q).trans F)
    (((f.step.slotTxnG w.left_blank k.left_blank ex).flow f.step.rays).trans
      (k.flow_right _)) ?_ p
  intro i
  refine w.right_blank.eq_slot k.final_blank ((w.flow_left _).trans F)
    (((l.step.slotTxnG w.right_blank k.right_blank ey).flow l.step.rays).trans
      (k.flow_left _)) ?_ q
  intro j
  dsimp only
  rw [pt_π, ← (s.slotTxnG_π _ _ _).pt,
    ← (f.step.slotTxnG_π _ _ _).pt, ← (l.step.slotTxnG_π _ _ _).pt, pt_π]
  exact congrArg _ (w.toWeft.pt_step f l k.toWeft ex.w ey.w ez.w pair g _ _)

theorem PeelTray.pt_step
    (f : s.Link L L') (l : s.Link M M')
    (t : PeelTray L M x y z) (t' : PeelTray L' M' x' y' z')
    (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (hx' : x'.BlankG g) (hy' : y'.BlankG g) (hz' : z'.BlankG g)
    (ex : f.step.MatchTray x x') (ey : l.step.MatchTray y y') (ez : s.MatchTray z z')
    (p : Pt (x.slotG g)) (q : Pt (y.slotG g)) :
    (s.slotTxnG hz hz' ez).pt ((t.stack hx hy hz).pt p q) =
      (t'.stack hx' hy' hz').pt ((f.step.slotTxnG hx hx' ex).pt p)
        ((l.step.slotTxnG hy hy' ey).pt q) :=
  QWeft.pt_step f l (t.qWeft hx hy hz) (t'.qWeft hx' hy' hz') ex ey ez
    (fun i _ _ _ _ e _ =>
      (t.pair_heq hx.valid _ _ _).trans (e.trans (t'.pair_heq hx'.valid i _ _).symm))
    p q

namespace PeelTray
variable (t : PeelTray L M x M.wx.unitTray z)

include t

lemma matchTray : L.step.MatchTray x z :=
  ⟨t.word,by simpa [unitTray] using t.ps⟩

theorem pt_unit (hx : x.BlankG g) (hz : z.BlankG g) (p : Pt (x.slotG g)) :
    (t.stack hx (M.wx.blank_unit g) hz).pt p (M.wx.unitPt g) =
      (L.step.slotTxnG hx hz t.matchTray).pt p := by
  let w := t.qWeft hx (M.wx.blank_unit g) hz
  have hπ : (M.wx.unitPt g).ap (M.wx.unitTray.πG g) = M.wx.unitPt g := Pt.ap_id _
  refine hx.eq_slot hz (w.flow_right (M.wx.unitPt g))
    ((L.step.slotTxnG hx hz t.matchTray).flow L.step.rays) ?_ p
  intro i
  dsimp only
  rw [← (L.step.slotTxnG_π _ _ _).pt, ← hπ, w.pt_π]
  exact congrArg _ (t.toTwo.pt_unit g hx.valid i)

end PeelTray

theorem Weft.pt_units (w : Weft L M (fun _ => 1) (fun _ => 1) (fun _ => 1))
    (g : Glass C.R) :
    (w.stack g).pt (L.wx.unitPt g) (M.wx.unitPt g) = V.unitPt g := by
  have t : Two L M (fun _ => 1) (fun _ => 1) (fun _ => 1) := ⟨w.apart,rfl,rfl⟩
  have eq : w = t.weft w.left := Weft.ext <| funext fun _ =>
    WW.Weave.ext (Equiv.ext fun _ => rfl)
  rw [eq]
  exact (t.pt_unit g w.left _).trans (L.step.pt_unit g)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb

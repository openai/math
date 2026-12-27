module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PlayRes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlainSee

/-!
# Local calculation of rectangle increases
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context}

namespace WX.PlotsRect
variable {W : WX C} {d e : W.I → W.P} {D E : W.α → C.R.Rect}
variable (h : W.PlotsRect d D) (k : W.PlotsRect e E) (p : ∀ i, D i ≤ E i)

include h k p in
lemma refines : (W.rectBox d).Refines (W.rectBox e) :=
  .of_subset rfl ((LegTwist.rectangle_le_rectangle ..).mpr ((h.le_iff k).mpr p)) fun _ a => a

lemma liftVec_inc (v) :
    (h.boardRep.liftVec v).ap (h.refines k p).hom = k.boardRep.liftVec (v.ap (h.inc k p)) := by
  have m : (W.rectBox d).pt (h.boardRep.liftVec v) ≤
      (W.rectBox e).pt (k.boardRep.liftVec (v.ap (h.inc k p))) := by
    rw [h.pt, k.pt]
    exact W.scalar.pt_mono (h.scalarPt_le k p v)
  rw [(h.refines k p).hom_map]
  exact Pt.val_ap_of_le m

include h k in
lemma res (i) :
    (C.plain (D i)).res (C.plain (E i)) = Box.inc C.specs (p i) := by
  rw [← (h.sees i).send_res (k.sees i) (h.refines k p)]
  refine (h.sees i).send_eq_of_vec (k.sees i) h.sound (fun v => ?_)
  rw [← h.boardRep.liftVec_vec v, h.liftVec_inc k p, k.vec_board, h.vec_board]
  rfl

end WX.PlotsRect

lemma Context.Plain.res_impl {D E : C.R.Rect}
    (h : C.Plain D) (k : C.Plain E) (p : D ≤ E) :
    (C.plain D).res (C.plain E) = Box.inc C.specs p := by
  obtain ⟨W,i,c⟩ := (h.block.union k.block).exists_cover
  exact ((c.mono Set.subset_union_left).plots h).res
    ((c.mono Set.subset_union_right).plots k) (fun _ => p) i

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

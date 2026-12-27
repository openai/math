module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.SpectatorPlain
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SpectatorUnit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.CaptureVec
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlainSee
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.QWeft.SlotNil

/-!
# Unit window vector in plain coordinates
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} (W : WX C) (g : Glass C.R)

lemma captures_bare : W.unitBox.CapturesG g (fun _ => C.bare) :=
  W.plots_base.captures.push g

lemma strict_bare : (W.captures_bare g).Strict :=
  W.plots_base.captures.strict_push W.plots_base.strict g

lemma sees_bare (i) : W.unitBox.SeesG g i C.bare :=
  (W.captures_bare g).sees i

private lemma basisUnit {s : Set ℝ} {D : C.R.Rect} (e : Box.base = D)
    (d : Box.On s D) (j) :
    (C.R.cert.supported.unit d e.le).raw = ((C.R.rectW.obj D).dot j).hom := by
  subst D
  refine Proj.Hom.ext_matrix (Matrix.ext fun i _ => ?_)
  erw [Box.Rep.Supported.unit_entry,Box.inc_id]
  rw [Subsingleton.elim (α := Box.Index _) default j]
  rfl

private lemma eval_unit (i) (j) :
    Vec.push (VP.eval i) (PlotsRect.unit W) = C.bare.raw.dot j :=
  Vec.ext (basisUnit (Box.onAxes_base realAxis).symm (W.plots_base.tile.fits.on i) j)

private lemma liftVec_unit :
    W.unitBox.pushVec g (W.plots_base.boardRep.liftVec (PlotsRect.unit W)) = W.unitVec g := by
  erw [← W.unitBox.pt_inj, Box.pushVec, Box.pt_more, Tray.moreSlot_nil]
  have m : W.unitBox.pt (W.plots_base.boardRep.liftVec (PlotsRect.unit W)) =
      W.ofScalar W.scalarUnit :=
    (W.plots_base.pt _).trans (congrArg _ (PlotsRect.scalarPt_unit W))
  rw [m]
  exact W.scalar_unit_push g

lemma vec_bare (i) (j) :
    (W.sees_bare g i).vec (W.unitVec g) = (C.bare.rawG g).dot j := by
  rw [← liftVec_unit]
  refine ((W.plots_base.sees i).vec_more g _).trans ?_
  rw [W.plots_base.vec_board,W.eval_unit i j]
  rfl

lemma unitRep_vec : (W.unitRep g).vec (W.unitVec g) = Vec.one := by
  rw [RepBy.vec_eq, Vec.push_one]
  exact Vec.ext (W.unitRep g).iso.inv_hom_id

lemma cmp_bare (i) (j) :
    ((W.sees_bare g i).cmp (W.unitRep g)).hom = ((C.bare.rawG g).dot j).hom := by
  apply (Category.id_comp _).symm.trans
  have h := W.vec_bare g i j
  erw [(W.sees_bare g i).vec_cmp (W.unitRep g), W.unitRep_vec] at h
  exact congrArg Vec.hom h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

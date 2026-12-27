module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Context.PlainBasis.PlainBasis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelSee
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.QWeft.SlotNil

/-!
# Rectangle comparison at exterior products
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open P2 Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {W : WX C} {L M : W.Limb}
variable {d : L.wx.I → W.P} {e : M.wx.I → W.P} {f : W.I → W.P}
variable {D E F : W.α → C.R.Rect}
variable (x : L.wx.PlotsRect d D) (y : M.wx.PlotsRect e E) (z : W.PlotsRect f F)
variable (a : L.Apart M) (g : ∀ i, (D i).Glue (E i) (F i))

namespace WX.PlotsRect
open Limb

include x y z a g in
lemma peelBox : PeelBox L M (L.wx.rectBox d) (M.wx.rectBox e) (W.rectBox f) := by
  refine ⟨⟨⟨a,rfl,rfl⟩,.refl _⟩,?_⟩
  change L.joinMap M (LegTwist.rectangle d) (LegTwist.rectangle e) = LegTwist.rectangle f
  refine stamp_ext (fun i => ?_)
  rw [stamp_join, x.stamp, y.stamp, z.stamp, ← (g i).plus_eq]
  change _ = LegTwist.rectangle ((D i).pole + (E i).pole - fun _ => C.R.ref)
  rw [add_sub_assoc,map_add,map_sub,LegTwist.boxplus_eq]
  rfl

lemma vec_pair (v w) :
    (x.peelBox y z a g).vec x.sound.blank y.sound.blank z.sound.blank
      (x.boardRep.liftVec v) (y.boardRep.liftVec w) =
      z.boardRep.liftVec ((Vec.prod (a.tensorG (.clear _)) v w).ap (x.pair y z a g).hom) := by
  let b := x.peelBox y z a g
  let q := b.toPeelTray.qWeft x.sound.blank y.sound.blank z.sound.blank
  rw [← (W.rectBox f).pt_inj]
  refine (b.pt x.sound.blank y.sound.blank z.sound.blank _ _).symm.trans ?_
  change q.stack.pt ((L.wx.rectBox d).pt _) ((M.wx.rectBox e).pt _) = _
  rw [x.pt, y.pt, z.pt]
  exact (q.pt_nil _ _).trans ((q.toWeft.pt_scalar _ _).trans
    (congrArg W.ofScalar (x.scalarPt_pair y z a g v w)))

end WX.PlotsRect

namespace Context.PlainBasis

lemma knot_pair (i) :
    VP.knot (x.pair y z a g) i = Dress.peel (dress C (D i)) (dress C (E i)) (dress C (F i)) := by
  let b := x.peelBox y z a g
  apply VP.knot_eq _ (b.peel (sees x i) (sees y i) (sees z i)).tight
  intro v w
  rw [VP.knot_vec]
  have r := b.peel_vec (sees x i) (sees y i) (sees z i)
    (x.boardRep.liftVec v) (y.boardRep.liftVec w)
  rw [vec x,vec y,x.vec_pair y z a g,vec z] at r
  exact r.symm

include x y z a in
lemma vec_dot (i) (u v) :
    (Dress.peel (dress C (D i)) (dress C (E i)) (dress C (F i))).vec
      ((dress C (D i)).raw.dot u) ((dress C (E i)).raw.dot v) =
      (dress C (F i)).raw.dot ((g i).physical.pair u v) := by
  erw [← knot_pair x y z a g, (VP.knot_tight ..).vec_dot]
  exact Vec.ext (Proj.Hom.ext_matrix (Matrix.ext fun j _ => x.pair_hom y z a g i j u v))

theorem glue_vec {D E F : C.R.Rect} (hd : C.Plain D) (he : C.Plain E) (h : D.Glue E F) (u v) :
    (Dress.peel (dress C D) (dress C E) (dress C F)).vec
      ((dress C D).raw.dot u) ((dress C E).raw.dot v) =
      (dress C F).raw.dot (h.physical.pair u v) := by
  have hf := hd.glue he h
  apply hd.block.pair he.block h.disjoint hf.block
  intro W i L M a cd ce cf
  exact vec_dot (cd.plots hd) (ce.plots he) (cf.plots hf) a (fun _ => h) i u v

end Context.PlainBasis
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4

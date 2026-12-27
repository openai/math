module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.RectRep
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.QWeft.SlotNil

/-!
# Steps on rectangle presentations
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlotsRect
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory

variable {C : Context} {W V : WX C} {d : W.I → W.P} {D : W.α → C.R.Rect}
variable (h : W.PlotsRect d D) (s : W.Step V)
variable {e : V.I → V.P} (k : V.PlotsRect e (fun i => D (s.r i)))

lemma scalarPt_step (v : Vec h.board) :
    s.scalarPt (h.scalarPt v) = k.scalarPt (Vec.push s.pull v) := by
  refine (congrArg s.scalarGrow.pt
    (C.R.reidx_frectPt W.b W.scalarAxes d h.width s.r s.linLe.le s.linLe.lin (h.deck v))).trans ?_
  refine C.R.grow_frectPt_raw V.b s.scalarSub _ k.width ?_ (fun i => ?_)
  · intro i
    exact (h.physical _).trans (k.physical i).symm
  · exact (h.raw_deck v (s.r i)).trans (k.raw_deck (Vec.push s.pull v) i).symm

lemma step_liftVec (v : Vec h.board) :
    s.vec h.sound.blank k.sound.blank (h.matchesBox s k (fun _ => rfl))
      (h.boardRep.liftVec v) = k.boardRep.liftVec (Vec.push s.pull v) := by
  rw [← (V.rectBox e).pt_inj,s.pt_vec,h.pt,k.pt,s.slotTxn_nil]
  exact (s.pt_scalar _).trans (congrArg _ (h.scalarPt_step s k v))

section
variable {i : W.α} {X : Dress C}

/-- Comparison from literal global matrices to arbitrary dressed coordinates. -/
abbrev cmp (x : (W.rectBox d).Sees i X) :
    C.specs.obj (D i) ≅ X.raw :=
  x.cmp h.boardRep

lemma cmp_vec (x : (W.rectBox d).Sees i X) (v) :
    (Vec.push (VP.eval i) v).ap (h.cmp x).hom = x.vec (h.boardRep.liftVec v) := by
  rw [x.vec_cmp h.boardRep, RepBy.vec_liftVec]

lemma cmp_step {j : V.α}
    (x : (W.rectBox d).Sees (s.r j) X)
    (y : (V.rectBox e).Sees j X) :
    h.cmp x = k.cmp y := by
  apply Iso.ext
  refine ((Vec.span_univ h.board).push (VP.eval (s.r j))).ext (Vec.span_univ _) ?_
  rintro _ ⟨v,_,rfl⟩
  refine ((h.cmp_vec x v).trans ?_).trans (k.cmp_vec y (Vec.push s.pull v)).symm
  rw [← h.step_liftVec s k v]
  exact (Box.SeesG.vec_step s x y _ _).symm

lemma cmp_basis
    (p : C.Plain (D i)) {a : (basis p.block).I → (basis p.block).P}
    (b : (basis p.block).PlotsRect a (fun _ => D i))
    (x : (W.rectBox d).Sees i X)
    (y : ((basis p.block).rectBox a).Sees () X) :
    h.cmp x = b.cmp y := by
  have c := (W.covers_spot i).mono (h.live i)
  have l := c.plots p
  have z := x.step (j := ()) (h.matchesBox (W.spotStep i) l (fun _ => rfl)) l.sound.blank
  exact (h.cmp_step (W.spotStep i) l x z).trans
    (b.cmp_step c.basis.step l y z).symm

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.PlotsRect

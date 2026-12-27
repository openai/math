module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft.WeftLaws
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtPMat

/-!
# Coherence of external comparison on slots
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 Log SharedCat
variable {C : Context} {W : WX C} {g : Glass C.R}

lemma Tray.BlankG.eq_slot {V : WX C} {h : Glass C.R} {x : W.Tray} {y : V.Tray}
    (hx : x.BlankG g) (hy : y.BlankG h)
    {f k : Pt (x.slotG g) → Pt (y.slotG h)}
    (hf : Pt.Flow W.rays V.rays f) (hk : Pt.Flow W.rays V.rays k)
    (e : ∀ p : Pt (W.XG g x.w), f (p.ap (x.πG g)) = k (p.ap (x.πG g))) :
    ∀ p, f p = k p :=
  Pt.eq_slot hx.ambient hx.regular hy.pm.toIsWeak hf hk e

namespace Limb.QWeft
variable {A B D L M : W.Limb}
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray}

section
variable (w : QWeft L M g x y z)
variable (p : Pt (x.slotG g)) (q : Pt (y.slotG g))

lemma flow_right : Pt.Flow L.wx.rays W.rays (fun p => w.stack.pt p q) :=
  w.stack.flow_right q (L.raysRight M _)

lemma flow_left : Pt.Flow M.wx.rays W.rays (w.stack.pt p) :=
  w.stack.flow_left p (L.raysLeft M _)

theorem pt_swap : w.swap.stack.pt q p = w.stack.pt p q := by
  refine w.left_blank.eq_slot w.final_blank (w.swap.flow_left q) (w.flow_right q) ?_ p
  intro a
  refine w.right_blank.eq_slot w.final_blank (w.swap.flow_right (a.ap _))
    (w.flow_left (a.ap _)) ?_ q
  intro b
  dsimp only
  rw [pt_π, pt_π]
  exact congrArg _ (w.toWeft.pt_swap g _ _)

theorem pt_more (k : g.Over) (p : Pt (x.slotG g)) (q : Pt (y.slotG g)) :
    (w.more k).stack.pt ((x.moreSlot g k).pt p) ((y.moreSlot g k).pt q) =
      (z.moreSlot g k).pt (w.stack.pt p q) := by
  have F := (z.moreSlot g k).flow (.id W.rays)
  refine w.left_blank.eq_slot (w.more k).final_blank
    (((x.moreSlot g k).flow (.id _)).trans ((w.more k).flow_right ((y.moreSlot g k).pt q)))
    ((w.flow_right q).trans F) ?_ p
  intro a
  refine w.right_blank.eq_slot (w.more k).final_blank
    (((y.moreSlot g k).flow (.id _)).trans
      ((w.more k).flow_left ((x.moreSlot g k).pt (a.ap _))))
    ((w.flow_left (a.ap _)).trans F) ?_ q
  intro b
  dsimp only
  rw [← (x.moreSlot_π g k).pt, ← (y.moreSlot_π g k).pt, pt_π, pt_π,
      ← (z.moreSlot_π g k).pt]
  exact congrArg _ (w.toWeft.pt_more g k _ _)

end

theorem pt_assoc
    {a : A.wx.Tray} {b : B.wx.Tray} {d : D.wx.Tray}
    (u : Under A L) (v : Under B L) (t : Under B M) (s : Under D M)
    (f : QWeft u.limb v.limb g a b x) (h : QWeft L D g x d z)
    (k : QWeft t.limb s.limb g b d y) (m : QWeft A M g a y z)
    (pair : ∀ i j l n, h.pair i (f.pair i (j,l),n) = m.pair i (j,k.pair i (l,n)))
    (p : Pt (a.slotG g)) (q : Pt (b.slotG g)) (r : Pt (d.slotG g)) :
    h.stack.pt (f.stack.pt p q) r = m.stack.pt p (k.stack.pt q r) := by
  refine m.left_blank.eq_slot m.final_blank
    ((f.flow_right q).trans (h.flow_right r)) (m.flow_right (k.stack.pt q r)) ?_ p
  intro e
  refine f.right_blank.eq_slot m.final_blank
    ((f.flow_left (e.ap _)).trans (h.flow_right r))
    ((k.flow_right r).trans (m.flow_left (e.ap _))) ?_ q
  intro i
  refine h.right_blank.eq_slot m.final_blank
    (h.flow_left (f.stack.pt (e.ap _) (i.ap _)))
    ((k.flow_left (i.ap _)).trans (m.flow_left (e.ap _))) ?_ r
  intro j
  dsimp only
  rw [pt_π, pt_π, pt_π, pt_π]
  exact congrArg _ (Weft.pt_assoc u v t s f.toWeft h.toWeft k.toWeft m.toWeft pair g e i j)

end Limb.QWeft

namespace Limb.PeelBox
variable {A B D L M : W.Limb}
variable {x : L.wx.Box} {y : M.wx.Box} {z : W.Box}

theorem vec_swap (f : PeelBox L M x y z) (k : PeelBox M L y x z)
    (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (p : Vec (x.secG g)) (q : Vec (y.secG g)) :
    k.vec hy hx hz q p = f.vec hx hy hz p q := by
  have e : k.qWeft hy hx hz = (f.qWeft hx hy hz).swap := by
    have hz' : z.w = fun _ => 1 := by rw [← f.word,k.scalar]; rfl
    refine QWeft.ext ?_
    funext i
    refine WW.Weave.ext (Equiv.ext ?_)
    intro _
    have : Subsingleton (z.w i).ι := by rw [hz']; exact inferInstanceAs (Subsingleton Unit)
    exact Subsingleton.elim _ _
  refine Pt.mk_eq_mk.mp ?_
  rw [← k.pt, ← f.pt]
  change (k.qWeft hy hx hz).stack.pt _ _ = _
  rw [e]
  exact (f.qWeft hx hy hz).pt_swap _ _

theorem vec_assoc
    {a : A.wx.Box} {b : B.wx.Box} {d : D.wx.Box}
    (u : Under A L) (v : Under B L) (t : Under B M) (s : Under D M)
    (f : PeelBox u.limb v.limb a b x) (h : PeelBox L D x d z)
    (k : PeelBox t.limb s.limb b d y) (m : PeelBox A M a y z)
    (ha : a.BlankG g) (hb : b.BlankG g) (hd : d.BlankG g)
    (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (p : Vec (a.secG g)) (q : Vec (b.secG g)) (r : Vec (d.secG g)) :
    h.vec hx hd hz (f.vec ha hb hx p q) r = m.vec ha hy hz p (k.vec hb hd hy q r) := by
  refine Pt.mk_eq_mk.mp ?_
  rw [← h.pt, ← f.pt, ← m.pt, ← k.pt]
  refine QWeft.pt_assoc u v t s (f.qWeft ha hb hx) (h.qWeft hx hd hz)
    (k.qWeft hb hd hy) (m.qWeft ha hy hz) (fun i j l n => eq_of_heq ?_) _ _ _
  exact ((h.pair_heq hx.valid _ _ _).trans (f.pair_heq ha.valid _ _ _)).trans
    (m.pair_heq ha.valid _ _ _).symm

end Limb.PeelBox

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Seats
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.To
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Box.CapturesG.CaptureVec
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftStep

/-!
# Bells with passive windows

Compute pairing against a restored vacuum on captured sections. At each
row the comparison is the raw tensor unitor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat


namespace BSD.P4.Snake

set_option maxHeartbeats 30000

open P2 Log WX WX.Limb

namespace Bell

variable {C : Context} (W : WX C)

/-- Vacuum at base. -/
def vac {d : W.T} (e : d = .base W.ref) :
    RepAt W.unitTray.slot d (vunit W.vp) :=
  e.symm ▸ W.unitRep (.clear _)

variable {W} {L M : W.Limb}
variable {x : L.wx.Box} {z : W.Box} {X : W.α → Dress C}
variable (t : PeelTray L M x.toTray M.wx.unitTray z.toTray)
variable (hx : x.Captures X) (hz : z.Captures X)

/-- Weft pairing against passive spectator. -/
abbrev w := t.qWeft hx.sound.blank (M.wx.blank_unit _) hz.sound.blank

abbrev cross (i) := t.apart.cross (.clear _) i

abbrev ev (W : WX C) (i) : W.vp ⥤ RawOver ((Glass.clear C.R).live (W.support i)) := VP.evalOver i

abbrev tested (i v) := Vec.push (ev L.wx i) (hx.vec v)

abbrev raw (i v) := Vec.push (ev W i) (hz.vec v)

abbrev enlarge (i) := RawOver.enlarge (cross t i).left

abbrev toRoom (i) := RawOver.enlargeReindex (cross t i).left

variable (i : W.α)

section
variable (e : L.step.MatchBox x z)

abbrev move (v) := L.step.vec hx.sound.blank hz.sound.blank e v

lemma move_vec (v) :
    raw hz i (move hx hz e v) = Vec.push (enlarge t i) (tested hx i v) := by
  have f : Vec.push (VP.eval i) (hz.vec (move hx hz e v)) =
      Vec.push (VP.eval i) (hx.vec v) := by
    rw [hz.eval_vec,hx.eval_vec]
    exact Box.SeesG.vec_step _ _ _ e v
  exact Vec.ext (Proj.Hom.raw_ext (congrArg Vec.hom f))

lemma play (v) :
    (w t hx hz).stack.pt (x.pt v) (M.wx.unitPt _) = z.pt (move hx hz e v) :=
  (t.pt_unit ..).trans (L.step.pt_vec _ _ e v).symm

end

lemma span : Vec.Span (Set.range (tested hx i)) := by
  apply ((Vec.span_univ hx.vp).push (ev L.wx i)).mono
  rintro _ ⟨v,_,rfl⟩
  obtain ⟨v,rfl⟩ := hx.vec_surjective v
  exact ⟨v,rfl⟩

lemma hitUnit (W : WX C) :
    (vac W rfl).RelVec (W.unitPt _).val Vec.one :=
  RepBy.Rel.symm (i := Iso.refl _) (RepBy.Rel.iso (W.unitRep _))

variable {d : M.wx.T} (base : d = .base M.wx.ref)

lemma right (j : L.joinMap M x.d d = z.d) :
    (ev W i).mapIso ((w t hx hz).stack.repIsoTo j hx.rep (vac _ base) hz.rep) =
      ((cross t i).kron.runit (toRoom t i) ((ev L.wx i).obj hx.vp)).iso := by
  cases base
  have e : L.step.MatchBox x z :=
    ⟨t.matchTray, by rw [← L.joinMap_right_base M]; exact j⟩
  apply Iso.ext
  refine ((span hx i).prod Vec.span_one (cross t i).kron.biAdd).ext (Vec.span_univ _) ?_
  rintro _ ⟨_,⟨v,rfl⟩,_,rfl,rfl⟩
  refine Eq.trans ?_ ((cross t i).kron.vec_runit (toRoom t i) (tested hx i v)).symm
  have a := (w t hx hz).stack.repIsoTo_vec j hx.rep (vac _ rfl) hz.rep
    (hx.rep.rel_vec v) (hitUnit M.wx) (hz.rep.rel_vec _) (play t hx hz e v)
  exact (Vec.push_ap (ev W i) _ _).trans
    ((congrArg (Vec.push (ev W i)) a).trans (move_vec t hx hz i e v))

lemma left (j : M.joinMap L d x.d = z.d) :
    (ev W i).mapIso ((w t hx hz).swap.stack.repIsoTo j (vac _ base) hx.rep hz.rep) =
      ((cross t i).swap.kron.lunit (toRoom t i) ((ev L.wx i).obj hx.vp)).iso := by
  cases base
  have e : L.step.MatchBox x z :=
    ⟨t.matchTray, by rw [← M.joinMap_left_base L]; exact j⟩
  apply Iso.ext
  refine (Vec.span_one.prod (span hx i) (cross t i).swap.kron.biAdd).ext (Vec.span_univ _) ?_
  rintro _ ⟨_,rfl,_,⟨v,rfl⟩,rfl⟩
  refine Eq.trans ?_ ((cross t i).swap.kron.vec_lunit (toRoom t i) (tested hx i v)).symm
  have a := (w t hx hz).swap.stack.repIsoTo_vec j (vac _ rfl) hx.rep hz.rep
    (hitUnit M.wx) (hx.rep.rel_vec v) (hz.rep.rel_vec _)
    (((w t hx hz).pt_swap ..).trans (play t hx hz e v))
  exact (Vec.push_ap (ev W i) _ _).trans
    ((congrArg (Vec.push (ev W i)) a).trans (move_vec t hx hz i e v))

end Bell

open P2 _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound P6 P6.Motion
open Log

namespace Theme.Recital

set_option maxHeartbeats 30000

variable {T : Theme} {C : Context} {coeff : ℝ → Wrd Unit}
  {cap : ℝ → Wide.Pole (BSD.Place ℚ)}
  (h : T.Recital C coeff cap)
variable {o : Voice} {s t : Finset ℝ} {x y : ℝ} {e : Edge ℝ}

lemma base_vac (o : Voice) :
    h.X.height (s := o.axes T) .vac T.restore = .base (h.W o).ref := by
  rw [Perf.height,Perf.pitch_restore,Perf.bias_vac,add_zero,h.base_X o]

abbrev vac (o : Voice) : (h.player o).Vac (unit T C o) :=
  ⟨(h.paint o).rep (Bell.vac (h.W o) (h.base_vac o)), by
    rw [base_vac]
    exact (h.paint o).conc ((h.W o).sound_unit _)⟩

abbrev istack (d : Duet) {a : (h.W d.left).Tray} {b : (h.W d.right).Tray}
    {c : (h.W d.out).Tray}
    (w : QWeft (h.X.L d) (h.X.R d) (.clear _) a b c) :
    Stack (h.X.tensor d).day (h.X.link d) a.slot b.slot c.slot :=
  w.stack

lemma step (d : Duet) {a : (h.W d.left).Tray} {b : (h.W d.right).Tray}
    {c : (h.W d.out).Tray}
    (w : QWeft (h.X.L d) (h.X.R d) (.clear _) a b c)
    {f g k} (e : h.X.link d f g = k)
    {p q r} (x : RepAt a.slot f p) (y : RepAt b.slot g q) (z : RepAt c.slot k r) :
    (h.M.stack d w).repIsoTo e
      ((h.paint _).rep x) ((h.paint _).rep y) ((h.paint _).rep z) =
    (h.eval d.out).mapIso ((h.istack d w).repIsoTo e x y z) := by
  cases e
  rw [Stack.repIsoTo_rfl,Stack.repIsoTo_rfl]
  exact ((h.pair d).repIso w x y z).trans (Iso.refl_trans _)

open Staff

set_option maxHeartbeats 100000 in
lemma left (i : Faces T.L) :
    (h.M.leftStack i).repIsoTo (h.X.link_l i)
      (h.vac .ba).rep (Staff.L.item h i).rep (Y.item h (subfan T.L_pos i)).rep =
    (h.folder.hookL h).bell i := by
  let j := subfan T.L_pos i
  let t := h.X.peelL (apex_in i) (Line.l.lit i)
  let x := Staff.L.panel h i
  let z := Y.panel h j
  let w := (Bell.w (L := h.X.R .bal) (M := h.X.L .bal) (x := x) (z := z)
    t (Staff.L.capture h i) (Y.capture h j)).swap
  exact (h.step .bal w (h.X.link_l i)
    (Bell.vac _ (h.base_vac .ba)) (Staff.L.rep h i) (Y.rep h j)).trans
    (Bell.left (L := h.X.R .bal) (M := h.X.L .bal) (x := x) (z := z)
      t (Staff.L.capture h i) (Y.capture h j) ()
      (h.base_vac .ba) (h.X.link_l i))

set_option maxHeartbeats 100000 in
lemma right (i : Faces T.B) :
    (h.M.rightStack i).repIsoTo (h.X.link_b i)
      (Staff.B.item h i).rep (h.vac .al).rep (Y.item h (subfan T.B_pos i)).rep =
    (h.folder.hookR h).bell i := by
  let j := subfan T.B_pos i
  let t := h.X.peelB (apex_in i) (Line.b.lit i)
  let x := Staff.B.panel h i
  let z := Y.panel h j
  let w := Bell.w (L := h.X.L .bal') (M := h.X.R .bal') (x := x) (z := z)
    t (Staff.B.capture h i) (Y.capture h j)
  exact (h.step .bal' w (h.X.link_b i)
    (Staff.B.rep h i) (Bell.vac _ (h.base_vac .al)) (Y.rep h j)).trans
    (Bell.right (L := h.X.L .bal') (M := h.X.R .bal') (x := x) (z := z)
      t (Staff.B.capture h i) (Y.capture h j) ()
      (h.base_vac .al) (h.X.link_b i))

end Theme.Recital
end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer

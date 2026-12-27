module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftCore
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.PeelCore

/-!
# Scalar spectator geometry in a window

`PeelBox` can be witnessed by tray/box plugging, is inherited by
Steps compatible with limb links, and can be checked on addresses
for a singleton window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open SharedCat P2
variable {C : Context} (W : WX C) {V : WX C}

lemma stamp_boxplus (i) (d e : W.T) :
    W.stamp i (d.boxplus W.ref e) =
      (W.stamp i d).boxplus C.R.ref (W.stamp i e) := by
  simp only [stamp_apply, LegTwist.eval_boxplus]
  exact LegTwist.inflate_boxplus ..

variable {W}

namespace Limb
variable (L M : W.Limb)

theorem stamp_join (i) (d : L.wx.T) (e : M.wx.T) :
    W.stamp i (L.joinMap M d e) =
      (L.wx.stamp i d).boxplus C.R.ref (M.wx.stamp i e) := by
  rw [joinMap_apply, stamp_boxplus, L.step.stamp_tm, M.step.stamp_tm]
  rfl

lemma joinMap_comm (d : L.wx.T) (e : M.wx.T) :
    L.joinMap M d e = M.joinMap L e d :=
  LegTwist.boxplus_comm ..

@[instance_reducible] def plugTray (x : L.wx.Tray) (y : M.wx.Tray) : W.Tray where
  w := L.step.word x.w
  ps := x.ps.map L.step.tm.cut ++ y.ps.map M.step.tm.cut

@[instance_reducible] def plug (x : L.wx.Box) (y : M.wx.Box) : W.Box :=
  (L.plugTray M x.toTray y.toTray).box (L.joinMap M x.d y.d)

@[simp] lemma plug_addr (x : L.wx.Box) (y : M.wx.Box) (i) :
    (L.plug M x y).addr i = (x.addr i).attach C.R.ref (y.addr i) := by
  refine TCell.ext (L.step.tray_stampW i x.toTray) ?_ (stamp_join ..)
  rw [Box.addr_ps,TCell.attach_ps,Box.addr_ps,Box.addr_ps]
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (L.step.tray_stampCuts i x.toTray) (M.step.tray_stampCuts i y.toTray))
  exact Multiset.coe_eq_coe.mpr (List.map_append (f := (W.stamp i).cut) ▸ List.Perm.refl _)

variable {L M}

lemma Apart.plugTray (h : L.Apart M) (x : L.wx.Tray) {y : M.wx.Tray} (e : y.w = fun _ => 1) :
    PeelTray L M x y (L.plugTray M x y) := ⟨⟨h,e,rfl⟩,.refl _⟩

lemma Apart.plug (h : L.Apart M) (x : L.wx.Box) {y : M.wx.Box} (e : y.w = fun _ => 1) :
    PeelBox L M x y (L.plug M x y) := ⟨h.plugTray _ e,rfl⟩

namespace PeelTray
variable {x : L.wx.Tray} {y : M.wx.Tray} {z : W.Tray} (t : PeelTray L M x y z)
include t

lemma same_plug : (L.plugTray M x y).Same z := ⟨t.word,t.ps⟩

lemma same {x' y' z'} (a : x.Same x') (b : y.Same y') (c : z.Same z') :
    PeelTray L M x' y' z' :=
  ⟨⟨t.apart,b.w.symm.trans t.scalar,by rw [← a.w,t.word,c.w]⟩,
    ((a.ps.map _).append (b.ps.map _)).symm.trans (t.ps.trans c.ps)⟩

lemma cutL (p : Cut L.wx.T) :
    PeelTray L M (x.cut p) y (z.cut (L.step.tm.cut p)) :=
  ⟨t.toTwo, t.ps.cons _⟩

lemma cutR (p : Cut M.wx.T) :
    PeelTray L M x (y.cut p) (z.cut (M.step.tm.cut p)) :=
  ⟨t.toTwo, List.perm_middle.trans (t.ps.cons _)⟩

lemma swap (e : x.w = fun _ => 1) : PeelTray M L y x z :=
  ⟨⟨t.apart.symm,e,by rw [← t.word, t.scalar, e]; rfl⟩,
    List.perm_append_comm.trans t.ps⟩

lemma step {L' M' : V.Limb} {s : W.Step V}
    (f : s.Link L L') (g : s.Link M M') (h : L'.Apart M')
    {x' y' z'}
    (a : f.step.MatchTray x x') (b : g.step.MatchTray y y') (c : s.MatchTray z z') :
    PeelTray L' M' x' y' z' := by
  refine ⟨⟨h, by rw [← b.w, t.scalar]; rfl, ?_⟩, ?_⟩
  · rw [← a.w, ← c.w, ← t.word, f.word_square]
  · refine ((a.ps.map _).append (b.ps.map _)).symm.trans (List.Perm.trans ?_ c.ps)
    have e := t.ps.map s.tm.cut
    rw [List.map_append, List.map_map, List.map_map] at e
    change (((x.ps.map (L.step.tm.trans s.tm).cut) ++
      (y.ps.map (M.step.tm.trans s.tm).cut)).Perm _) at e
    rw [← Step.trans_tm, ← Step.trans_tm, f.step_square, g.step_square,
      Step.trans_tm, Step.trans_tm] at e
    rw [List.map_map, List.map_map]
    exact e

end PeelTray

namespace PeelBox
variable {x : L.wx.Box} {y : M.wx.Box} {z : W.Box}

section
variable (t : PeelBox L M x y z)
include t

lemma same_plug : (L.plug M x y).Same z := ⟨t.toPeelTray.same_plug,t.d⟩

lemma same {x' y' z'} (a : x.Same x') (b : y.Same y') (c : z.Same z') :
    PeelBox L M x' y' z' :=
  ⟨t.toPeelTray.same a.toSame b.toSame c.toSame, by rw [← a.d, ← b.d,t.d,c.d]⟩

lemma addr (i) : z.addr i = (x.addr i).attach C.R.ref (y.addr i) :=
  (t.same_plug.addr i).symm.trans (plug_addr ..)

lemma scalar_addr (i) : (y.addr i).w = 1 := by
  rw [Box.addr_w, Tray.stampW, t.scalar]; rfl

lemma cutL (p : Cut L.wx.T) :
    PeelBox L M (x.cut p) y (z.cut (L.step.tm.cut p)) :=
  ⟨t.toPeelTray.cutL p,t.d⟩

lemma cutR (p : Cut M.wx.T) :
    PeelBox L M x (y.cut p) (z.cut (M.step.tm.cut p)) :=
  ⟨t.toPeelTray.cutR p,t.d⟩

lemma shiftL (d : L.wx.T) :
    PeelBox L M (x.shift d) y (z.shift (L.step.tm.lin d)) :=
  ⟨t.toPeelTray, by rw [Box.shift_d,Box.shift_d,(L.joinMap M).add₁,t.d]; rfl⟩

lemma shiftR (d : M.wx.T) :
    PeelBox L M x (y.shift d) (z.shift (M.step.tm.lin d)) :=
  ⟨t.toPeelTray, by rw [Box.shift_d,Box.shift_d,(L.joinMap M).add₂,t.d]; rfl⟩

lemma step {L' M' : V.Limb} {s : W.Step V}
    (f : s.Link L L') (g : s.Link M M') (h : L'.Apart M')
    {x' y' z'}
    (a : f.step.MatchBox x x') (b : g.step.MatchBox y y') (c : s.MatchBox z z') :
    PeelBox L' M' x' y' z' :=
  ⟨t.toPeelTray.step f g h a.toMatchTray b.toMatchTray c.toMatchTray,
    by rw [← a.d, ← b.d, ← f.joinMap, t.d, c.d]⟩

lemma swap (e : x.w = fun _ => 1) : PeelBox M L y x z :=
  ⟨t.toPeelTray.swap e, (joinMap_comm ..).trans t.d⟩

end

lemma of_addr (sg : Subsingleton W.α) (h : L.Apart M) (i : W.α)
    (ey : (y.addr i).w = 1)
    (e : z.addr i = (x.addr i).attach C.R.ref (y.addr i)) :
    PeelBox L M x y z := by
  have w : y.w = fun _ => 1 := by
    funext j; rw [sg.elim j i]; exact WW.reaxis_injective (M.wx.k i) ey
  exact (h.plug x w).same (.refl _) (.refl _)
    (.of_addr sg ((plug_addr _ _ _ _ i).trans e.symm))

end PeelBox

section
variable {A B D : W.Limb}

lemma joinMap_assoc (u : Under A L) (v : Under B L) (t : Under B M) (s : Under D M)
    (a : A.wx.T) (b : B.wx.T) (d : D.wx.T) :
    L.joinMap D (u.limb.joinMap v.limb a b) d = A.joinMap M a (t.limb.joinMap s.limb b d) :=
  stamp_ext fun _ => by simp only [stamp_join]; exact LegTwist.boxplus_assoc ..

end
end Limb
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

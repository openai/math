module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Ties
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.WeftStep

/-!
# Transport of peeled coordinates

Ties transport backwards along links. On singleton windows,
they transport both ways since projected columns can be sighted.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 SharedCat Log _root_.CategoryTheory CategoryTheory

variable {C : Context} {V W : WX C} {s : V.Step W} {g : Glass C.R}
variable {X Y Z : Dress C}

lemma Box.SeesG.match_step {x : V.Box} {y : W.Box} {i : W.α}
    (hx : x.SeesG g (s.r i) X) (hy : y.SeesG g i X) (one : Subsingleton W.α) :
    s.MatchBox x y :=
  s.matchBox_of_addr i one (hx.addr.trans hy.addr.symm)

namespace Limb.PeelBox

variable {L M : V.Limb} {L' M' : W.Limb}
variable {x : L.wx.Box} {y : M.wx.Box} {z : V.Box}
variable {x' : L'.wx.Box} {y' : M'.wx.Box} {z' : W.Box}
variable (b : PeelBox L M x y z) (b' : PeelBox L' M' x' y' z')

section
variable (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
variable (hx' : x'.BlankG g) (hy' : y'.BlankG g) (hz' : z'.BlankG g)

lemma pt_vec (v w) : z.pt (b.vec hx hy hz v w) =
    (b.toPeelTray.stack hx hy hz).pt (x.pt v) (y.pt w) :=
  (b.pt ..).symm

lemma vec_step
    (f : s.Link L L') (l : s.Link M M')
    (ex : f.step.MatchBox x x') (ey : l.step.MatchBox y y') (ez : s.MatchBox z z') (v w) :
    s.vec hz hz' ez (b.vec hx hy hz v w) =
      b'.vec hx' hy' hz' (f.step.vec hx hx' ex v) (l.step.vec hy hy' ey w) := by
  rw [← z'.pt_inj, s.pt_vec, b.pt_vec, b'.pt_vec, f.step.pt_vec, l.step.pt_vec]
  exact PeelTray.pt_step f l ..

lemma vec_more (k : g.Over) (v w) :
    b.vec (hx.more k) (hy.more k) (hz.more k) (x.moreVec g k v) (y.moreVec g k w) =
      z.moreVec g k (b.vec hx hy hz v w) := by
  rw [← z.pt_inj, b.pt_vec, x.pt_more, y.pt_more, z.pt_more, b.pt_vec]
  exact (b.qWeft hx hy hz).pt_more ..

end

variable {b b'} {K : Knot (X.rawG g) (Y.rawG g) (Z.rawG g)}

lemma Ties.eq {i : V.α} {hx : x.SeesG g i X} {hy : y.SeesG g i Y} {hz : z.SeesG g i Z}
    {K'} (tk : K.Tight) (e : b.Ties hx hy hz K) (e' : b.Ties hx hy hz K') (tk' : K'.Tight)
    (one : Subsingleton V.α) :
    K = K' := by
  apply tk.vec_ext tk'
  intro i j
  obtain ⟨v,hv⟩ := hx.dot one i
  obtain ⟨w,hw⟩ := hy.dot one j
  rw [← hv, ← hw]
  exact (e v w).trans (e' v w).symm

section
variable {i : W.α} (f : s.Link L L') (l : s.Link M M')
variable {hx : x.SeesG g (s.r i) X} {hy : y.SeesG g (s.r i) Y} {hz : z.SeesG g (s.r i) Z}
variable {hx' : x'.SeesG g i X} {hy' : y'.SeesG g i Y} {hz' : z'.SeesG g i Z}
include f l

lemma Ties.backward (one : Subsingleton W.α) (k : b'.Ties hx' hy' hz' K) :
    b.Ties hx hy hz K := by
  intro v w
  have ex : f.step.MatchBox x x' := hx.match_step hx' one
  have ey : l.step.MatchBox y y' := hy.match_step hy' one
  have ez : s.MatchBox z z' := hz.match_step hz' one
  rw [← hx.vec_step f.step hx' ex, ← hy.vec_step l.step hy' ey, k,
      ← b.vec_step b' _ _ _ _ _ _ f l ex ey ez, hz.vec_step s hz' ez]

lemma Ties.forward (one : Subsingleton W.α) (one' : Subsingleton V.α)
    (tk : K.Tight) (k : b.Ties hx hy hz K) :
    b'.Ties hx' hy' hz' K := by
  obtain ⟨K',k',tk',_⟩ := b'.exists_ties one hx' hy' hz'
  rw [k.eq tk (k'.backward f l one) tk' one']
  exact k'

end

lemma Ties.more {i : V.α} {hx : x.SeesG g i X} {hy : y.SeesG g i Y} {hz : z.SeesG g i Z}
    (one : Subsingleton V.α) (tk : K.Tight) (h : b.Ties hx hy hz K) (k : g.Over) :
    b.Ties (hx.more k) (hy.more k) (hz.more k) (K.push k.f) := by
  obtain ⟨K',h',tk',_⟩ := b.exists_ties one (hx.more k) (hy.more k) (hz.more k)
  have e : K.push k.f = K' := by
    apply (tk.push _).vec_ext tk'
    intro i j
    obtain ⟨v,hv⟩ := hx.dot one i
    obtain ⟨w,hw⟩ := hy.dot one j
    rw [← Raw.push_dot, ← hv, ← Raw.push_dot, ← hw, ← Knot.push_vec,
        h v w, ← hz.vec_more,
        ← hx.vec_more, ← hy.vec_more, ← b.vec_more]
    exact (h' ..).symm
  exact e.symm ▸ h'

end Limb.PeelBox
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

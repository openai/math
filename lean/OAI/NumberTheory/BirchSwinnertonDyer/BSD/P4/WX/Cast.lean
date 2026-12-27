module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Runs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.VecTiles
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.TensorChange
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRebase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.DaySlot

/-!
# Changing coefficients on a given exterior product comparison
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
open P2 Log SharedCat _root_.CategoryTheory CategoryTheory
variable {C : Context} {U V W : WX C} {L M : W.Limb}

namespace Limb

private def panel (h : L.Apart M) (g : Glass C.R) :
    VecPanel h.tensor (h.tensorG g) (g.pushVP L.wx) (g.pushVP M.wx) (g.pushVP W) where
  cmp := g.map.compareTensor (h.cross (.clear _)) (h.cross g)
    (fun _ => g.mem_live _) (fun _ => g.mem_live _) (fun _ => g.mem_live _)
  unit := g.map.compareTensor_vec _ _ _ _ _ _ _

namespace Weft

variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
variable (w : Weft L M x y z)

abbrev Cast (g : Glass C.R) := Stack (w.apart.tensorG g).day (L.joinMap M)
  (L.wx.XG g x) (M.wx.XG g y) (W.XG g z)

abbrev Clear := w.Cast (.clear _)

variable (S : w.Clear) (g : Glass C.R)

include S in
private lemma thaw_transfers :
    Stack.Transfers (L.joinMap M) (L.wx.XG g x) (M.wx.XG g y) (W.XG g z) := by
  have a := L.wx.isPMatG g w.left
  have b := M.wx.isPMatG g w.right
  have c := W.isPMatG g w.final
  exact S.transfers_rebase (L.wx.pushX g x) (M.wx.pushX g y) (W.pushX g z)
    (panel w.apart g).day.cmp
    (fun _ => LegTwist.joinMap_left_rays _ _ _ _ _)
    (fun _ => LegTwist.joinMap_right_rays _ _ _ _ _)
    a.toIsWeak b.toIsWeak c.toIsWeak (L.wx.isPMatG _ w.left).conc_high
    (M.wx.isPMatG _ w.right).conc_high
    (a.repr_high.mono fun _ => day_left_exact _)
    (fun _ => ⟨inferInstance,inferInstance⟩)

def thaw : w.Cast g :=
  S.rebase (L.wx.pushX g x) (M.wx.pushX g y) (W.pushX g z)
    (panel w.apart g).day.cmp (w.thaw_transfers S g)

lemma pt_thaw (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    (w.thaw S g).pt ((L.wx.pushX g x).pt p) ((M.wx.pushX g y).pt q) =
      (W.pushX g z).pt (S.pt p q) :=
  S.rebase_pt _ _ _ _ _ (panel w.apart g).day.unit p q

lemma thaw_right (q : Pt (M.wx.XG g y)) :
    Runs (L.step.pullG g) (fun p => (w.thaw S g).pt p q) :=
  w.apart.runs_right _ _

lemma thaw_left (p : Pt (L.wx.XG g x)) :
    Runs (M.step.pullG g) (fun q => (w.thaw S g).pt p q) :=
  w.apart.runs_left _ _

end Weft
end Limb

variable {g : Glass C.R}

lemma eq_pushX {x : U.α → Wrd U.I} {z : W.α → Wrd W.I} {k : Glass C.R}
    {F : U.vpG g ⥤ W.vpG k} [F.Additive] [Vec.Push F] [Vec.SpanPush F]
    (hx : U.Valid x) (hz : W.Valid z) {u v : Pt (U.XG g x) → Pt (W.XG k z)}
    (hu : Runs F u) (hv : Runs F v)
    (e : ∀ p, u ((U.pushX g x).pt p) = v ((U.pushX g x).pt p)) :
    ∀ p, u p = v p :=
  Runs.eq_rebase (U.pushX g x) (U.isPMatG _ hx) (W.isPMatG _ hz) hu hv e

namespace Limb.Weft
variable {A B D : W.Limb} {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}

lemma thaw_swap (w : Weft L M x y z) (S : w.Clear) (T : w.swap.Clear)
    (e : ∀ p q, T.pt q p = S.pt p q)
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (w.swap.thaw T g).pt q p = (w.thaw S g).pt p q := by
  refine eq_pushX w.left w.final (w.swap.thaw_left T g q) (w.thaw_right S g q) ?_ p
  intro a
  refine eq_pushX w.right w.final (w.swap.thaw_right T g _) (w.thaw_left S g _) ?_ q
  intro b
  dsimp only
  rw [pt_thaw, pt_thaw, e]

lemma thaw_assoc
    {a : W.α → Wrd A.I} {b : W.α → Wrd B.I} {d : W.α → Wrd D.I}
    (u : Under A L) (v : Under B L) (t : Under B M) (s : Under D M)
    (f : Weft u.limb v.limb a b x) (h : Weft L D x d z)
    (k : Weft t.limb s.limb b d y) (m : Weft A M a y z)
    (F : f.Clear) (H : h.Clear) (K : k.Clear) (N : m.Clear)
    (e : ∀ p q r, H.pt (F.pt p q) r = N.pt p (K.pt q r))
    (p : Pt (A.wx.XG g a)) (q : Pt (B.wx.XG g b)) (r : Pt (D.wx.XG g d)) :
    (h.thaw H g).pt ((f.thaw F g).pt p q) r =
      (m.thaw N g).pt p ((k.thaw K g).pt q r) := by
  refine eq_pushX f.left h.final
    ((f.thaw_right F g q).transAs (h.thaw_right H g r) u.step)
    (m.thaw_right N g _) ?_ p
  intro i
  refine eq_pushX f.right h.final
    ((f.thaw_left F g _).transAs (h.thaw_right H g r) v.step)
    ((k.thaw_right K g r).transAs (m.thaw_left N g _) t.step) ?_ q
  intro j
  refine eq_pushX h.right h.final
    (h.thaw_left H g _)
    ((k.thaw_left K g _).transAs (m.thaw_left N g _) s.step) ?_ r
  intro l
  dsimp only
  rw [pt_thaw, pt_thaw, pt_thaw, pt_thaw, e]

attribute [local instance] Vec.pushComp Vec.spanPush_comp

private lemma runs_more (W : WX C) (g : Glass C.R) (k : g.Over) (z : W.α → Wrd W.I) :
    Runs (k.pushVP W) (W.moreX g k z).pt :=
  Runs.txn (.id _) _

lemma thaw_more (w : Weft L M x y z) (S : w.Clear) (g : Glass C.R) (k : g.Over)
    (e : ∀ (U : WX C) (a : U.α → Wrd U.I) p,
      (U.pushX (g.trans k) a).pt p = (U.moreX g k a).pt ((U.pushX g a).pt p))
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (w.thaw S (g.trans k)).pt ((L.wx.moreX g k x).pt p) ((M.wx.moreX g k y).pt q) =
      (W.moreX g k z).pt ((w.thaw S g).pt p q) := by
  refine eq_pushX (k := g.trans k) w.left w.final
    ((runs_more _ g k _).transSwitch (w.thaw_right S (g.trans k) _))
    ((w.thaw_right S g q).trans (runs_more W g k z)) ?_ p
  intro i
  refine eq_pushX (k := g.trans k) w.right w.final
    ((runs_more _ g k _).transSwitch (w.thaw_left S (g.trans k) _))
    ((w.thaw_left S g _).trans (runs_more W g k z)) ?_ q
  intro j
  dsimp only
  rw [pt_thaw, ← e, ← e, ← e, pt_thaw]

end Limb.Weft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

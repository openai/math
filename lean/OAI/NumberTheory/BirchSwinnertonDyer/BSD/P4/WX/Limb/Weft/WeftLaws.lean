module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.SensorWeft

/-!
# Symmetry, associativity, coefficient compatibility of external comparison

As usual, expressed as equations on points.

In `pt_assoc`, `A B D` are three input limbs, `L M` are intermediate
limbs corresponding to the two bracketings. `Under A L` presents
`A` as a limb of `L`; etc. All that needs checking on weaves is
equality on coordinates.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft

open P2 Log SharedCat
variable {C : Context} {W : WX C} {A B D L M : W.Limb}
variable {a : W.α → Wrd A.I} {b : W.α → Wrd B.I} {d : W.α → Wrd D.I}
variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}

theorem pt_swap (w : Weft L M x y z) (g : Glass C.R)
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (w.swap.stack g).pt q p = (w.stack g).pt p q := by
  exact w.swapImpl g p q

theorem pt_more (w : Weft L M x y z) (g : Glass C.R) (k : g.Over)
    (p : Pt (L.wx.XG g x)) (q : Pt (M.wx.XG g y)) :
    (w.stack (g.trans k)).pt ((L.wx.moreX g k x).pt p) ((M.wx.moreX g k y).pt q) =
      (W.moreX g k z).pt ((w.stack g).pt p q) := by
  exact w.moreImpl g k p q

theorem pt_assoc
    (u : Under A L) (v : Under B L) (t : Under B M) (s : Under D M)
    (f : Weft u.limb v.limb a b x) (h : Weft L D x d z)
    (k : Weft t.limb s.limb b d y) (m : Weft A M a y z)
    (pair : ∀ i j l n, h.pair i (f.pair i (j,l),n) = m.pair i (j,k.pair i (l,n)))
    (g : Glass C.R)
    (p : Pt (A.wx.XG g a)) (q : Pt (B.wx.XG g b)) (r : Pt (D.wx.XG g d)) :
    (h.stack g).pt ((f.stack g).pt p q) r =
      (m.stack g).pt p ((k.stack g).pt q r) := by
  exact assocImpl u v t s f h k m pair g p q r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Weft

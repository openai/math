module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Cast
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Limb.Stack
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Macros
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Station.Works
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtDetect
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.TxnPt

/-!
# Construction of external comparison with reorderings

First work in clear glass. Postcompose the chart with the weave isomorphism
given by evaluating the corresponding weave word operation on the ambient
sheaf. Then apply change of coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD
open P2 SharedCat _root_.CategoryTheory CategoryTheory

namespace P2.Stack
variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {μ : BiAdd C D E} {τ : TMap₂ T U V} {X : Sh I T C} {Y : Sh J U D}
variable {Z Z' : Sh K V E} (S : Stack μ τ X Y Z) (i : Z ≅ Z')

def follow : Stack μ τ X Y Z' where
  app x y := S.app x y ≪≫ (Γiso i).app _
  naturality h k := by
    simp only [Iso.trans_hom, S.naturality_assoc, Category.assoc]
    congr 1
    exact (Γiso i).hom.naturality _
  conc hx hy := (S.conc hx hy).of_iso i

lemma pt_follow [HasVectors C] [HasVectors D] [HasVectors E] [Vec.Prod μ]
    (p : Pt X) (q : Pt Y) :
    (S.follow i).pt p q = (S.pt p q).ap i.hom := by
  simp only [follow,pt,vec,Iso.trans_hom,Pt.ap,Vec.ap_comp]
  rfl

lemma follow_refl : S.follow (.refl _) = S := by
  refine Stack.ext (fun x y => Iso.ext ?_)
  change (S.app x y).hom ≫ (Γmap (𝟙 _)).app _ = _
  simp

end P2.Stack

namespace P4.WX.Limb.Weft

variable {C : Context} {W : WX C} {L M : W.Limb}
variable {x : W.α → Wrd L.I} {y : W.α → Wrd M.I} {z : W.α → Wrd W.I}
variable (w : Weft L M x y z)

include w in
lemma valid_join : W.Valid (L.joinWord M x y) :=
  L.valid M w.left w.right

abbrev iso : W.XG (.clear _) (L.joinWord M x y) ≅ W.XG (.clear _) z :=
  W.station.weaveIso w.valid_join w.final w.w

def castClear : w.Clear :=
  (w.apart.chart w.left w.right rfl).follow w.iso

lemma pt_castClear (p : Pt (L.wx.XG (.clear _) x)) (q : Pt (M.wx.XG (.clear _) y)) :
    w.castClear.pt p q =
      ((w.apart.chart w.left w.right rfl).pt p q).ap w.iso.hom :=
  Stack.pt_follow ..

lemma castClear_pure (h : L.Apart M) (hx : L.wx.Valid x) (hy : M.wx.Valid y) :
    (pure h hx hy).castClear = h.chart hx hy rfl := by
  have e : (pure h hx hy).iso = .refl _ :=
    Iso.ext (W.station.weaveMap_refl (L.valid M hx hy))
  rw [castClear, e, Stack.follow_refl]

def stackImpl (g : Glass C.R) : w.Cast g :=
  w.thaw w.castClear g

private lemma clear {W : WX C} {x} (p : Pt (W.XG (.clear _) x)) :
    (W.pushX (.clear _) x).pt p = p :=
  W.moreX_id_pt ..

lemma stackImpl_clear : w.stackImpl (.clear _) = w.castClear := by
  refine Stack.ext_pt (L.joinMap_left_rays M) (L.joinMap_right_rays M)
    (W.isPMatG _ w.final).toIsWeak (L.wx.isPMatG _ w.left).spannedHigh
    (M.wx.isPMatG _ w.right).spannedHigh (fun p q => ?_)
  have a := w.pt_thaw w.castClear (.clear _) p q
  rw [clear p, clear q, clear] at a
  exact a

end P4.WX.Limb.Weft
end OAI.NumberTheory.BirchSwinnertonDyer.BSD

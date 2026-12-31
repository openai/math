module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.AmpZoom
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSupports
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutWk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.CutSquare

/-!
# Amplification rules
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

variable [Zoom] {S : Space} {k : ℕ}
variable {c : Ivl (zoom S k)} {I J K : Ivl S} {a b x y : Cut S}

lemma Apart.stdCut {α : Type*} [MulAction Sym α] {v : α} (d : Apart v x) :
    Apart v (x.map (zStd k)) := by rwa [Cut.apart_zStd]

lemma Apart.stdIvl {α : Type*} [MulAction Sym α] {v : α} (d : Apart v I) :
    Apart v (I.map (zStd k)) := by rwa [Ivl.apart_zStd]

namespace Ivl

lemma Has.ampSub (hx : I.Has x) (c : Ivl (zoom S k)) : (I.amp c).Has (I.ampSub c x) :=
  (hx.map _).cyl _

lemma ampSub_lo (I : Ivl S) (c : Ivl (zoom S k)) : I.ampSub c I.lo = (I.amp c).lo :=
  cyl_lo _ _

lemma ampSub_hi (I : Ivl S) (c : Ivl (zoom S k)) : I.ampSub c I.hi = (I.amp c).hi :=
  cyl_hi _ _

lemma ampSub_mono (I : Ivl S) (c : Ivl (zoom S k)) (d : x ≤ y) :
    I.ampSub c x ≤ I.ampSub c y :=
  cyl_mono _ _ (Cut.map_mono _ d)

lemma ampSub_sup (I : Ivl S) (h : c.Bare) (dx : Apart c x) (dy : Apart c y) :
    I.ampSub c (x ⊔ y) = I.ampSub c x ⊔ I.ampSub c y := by
  unfold ampSub
  rw [Cut.map_sup,cyl_sup _ h dx.stdCut dy.stdCut]

lemma amp_ident (I : Ivl S) (h : c.Bare) :
    I.ampRel I c I.ident = (I.amp c).ident := by
  unfold ampRel
  rw [Cut.map_ident,wk_ident _ h]

lemma amp_rev (I J : Ivl S) (h : c.Bare) (a) :
    J.ampRel I c a.rev = (I.ampRel J c a).rev := by
  unfold ampRel
  rw [Cut.map_rev,wk_rev _ _ h]

structure AmpOK (I : Ivl S) (c : Ivl (zoom S k)) : Prop where
  bare : c.Bare
  apart : Apart c I

namespace AmpOK

variable (hi : I.AmpOK c)
include hi

lemma d : Apart c (I.map (zStd k)) := hi.apart.stdIvl

lemma ampSub_inf (hx : I.Has x) (hy : I.Has y) (dx : Apart c x) (dy : Apart c y) :
    I.ampSub c (x ⊓ y) = I.ampSub c x ⊓ I.ampSub c y := by
  unfold ampSub
  rw [Cut.map_inf,cyl_inf (hx.map _) (hy.map _) hi.bare hi.d dx.stdCut dy.stdCut]

lemma rk : (I.amp c).rk = ZRank.std k I.rk * c.rk := by
  unfold amp
  rw [rk_tensor hi.bare hi.d,rk_zStd]

lemma size (hx : I.Has x) (dx : Apart c x) :
    (I.amp c).size (I.ampSub c x) = ZRank.std k (I.size x) * c.rk := by
  unfold amp ampSub
  rw [size_cyl (hx.map _) hi.bare hi.d dx.stdCut,size_zStd]

lemma gap (hx : I.Has x) (hy : I.Has y) (dx : Apart c x) (dy : Apart c y) :
    (I.ampSub c x).gap (I.ampSub c y) = ZRank.std k (x.gap y) * c.rk := by
  unfold ampSub
  rw [gap_cyl (hx.map _) (hy.map _) hi.bare hi.d dx.stdCut dy.stdCut,Cut.gap_zStd]

lemma le_iff (hc : c.rk ≠ 0) (hx : I.Has x) (hy : I.Has y) (dx : Apart c x) (dy : Apart c y) :
    I.ampSub c x ≤ I.ampSub c y ↔ x ≤ y := by
  refine ⟨fun h => ?_, ampSub_mono _ _⟩
  by_contra hn
  have hx : x.gap y ≠ 0 := fun e => hn (Cut.gap_eq_zero.mp e)
  apply hc
  calc
    _ = ZRank.std k (x.gap y)⁻¹ * ((I.ampSub c x).gap (I.ampSub c y)) := by
      rw [hi.gap ‹I.Has x› hy dx dy,← mul_assoc,← map_mul,inv_mul_cancel₀ hx,map_one,one_mul]
    _ = 0 := by rw [Cut.gap_eq_zero.mpr h,mul_zero]

variable (hj : J.AmpOK c) (da : Apart c a)
include hj da

lemma hom (ha : a.Hom I J) : (I.ampRel J c a).Hom (I.amp c) (J.amp c) :=
  (ha.map _).wk hi.bare hi.d hj.d da.stdCut

lemma iso (ha : a.Iso I J) : (I.ampRel J c a).Iso (I.amp c) (J.amp c) :=
  (ha.map _).wk hi.bare hi.d hj.d da.stdCut

lemma image (ha : a.Rel I J) (hx : I.Has x) (dx : Apart c x) :
    (I.ampRel J c a).image (I.ampSub c x) = J.ampSub c (a.image x) := by
  unfold ampRel ampSub
  rw [(ha.map _).image_wk (hx.map _) hi.bare hi.d hj.d da.stdCut dx.stdCut,Cut.map_image]

lemma preimage (ha : a.Rel I J) (hx : J.Has x) (dx : Apart c x) :
    (I.ampRel J c a).rev.image (J.ampSub c x) = I.ampSub c (a.rev.image x) := by
  rw [← amp_rev _ _ hi.bare,hj.image hi da.revK ha.rev hx dx]

lemma ker (ha : a.Rel I J) : (I.ampRel J c a).ker = I.ampSub c a.ker := by
  unfold ampRel ampSub
  rw [(ha.map _).ker_wk hi.bare hi.d hj.d da.stdCut,Cut.map_ker]

lemma epic (ha : a.Epic I J) : (I.ampRel J c a).Epic (I.amp c) (J.amp c) := by
  have h := hi.hom hj da ha.hom
  refine ⟨h, ?_⟩
  rw [← h.rel.image_hi,← ampSub_hi,hi.image hj da ha.rel I.has_hi hi.apart.hiK,ha.image_hi,
    ampSub_hi]

lemma seq (hk : K.AmpOK c) (db : Apart c b) (ha : a.Rel I J) (hb : b.Rel J K) :
    I.ampRel K c (a ≫ₖ b) = I.ampRel J c a ≫ₖ J.ampRel K c b := by
  unfold ampRel
  rw [Cut.map_seq,(ha.map _).wk_seq (hb.map _) hi.bare hi.d hj.d hk.d da.stdCut db.stdCut]

end AmpOK
end Ivl
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Stairs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Identity

/-!
# Obstruction stages

Span stages 0..card outer list, and a full stage. The full back
arrow remains a quasi-isomorphism. Between consecutive stages,
the scalar vertex map on the relevant leaves vanishes in derived,
via the pad hypothesis. Evaluation case: at the corresponding negative
vertex. Coevaluation case: on every positive face slot.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut

namespace BSD.P4.Snake

variable {ι T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C]
  {S : Scene ι T} {V : Bundle S (CochainComplex C ℤ)}

namespace TwistTwice

abbrev re (V : Bundle S (CochainComplex C ℤ)) (d e) :=
  (V.twist e).twist d

variable {d e d' e' : T}

def slot (V : Bundle S (CochainComplex C ℤ)) (d e F t) :
    ((re V d e).slot F).obj t ≅ (V.slot F).obj (t+d+e) :=
  ((V.twist e).slotTwist F d).app t ≪≫ (V.slotTwist F e).app _

@[reassoc]
lemma π_slot (F t) :
    ((re V d e).π F).app t ≫ (slot V d e F t).hom = (V.π F).app (t+d+e) := by
  rw [slot, Iso.trans_hom, Iso.app_hom, ← Category.assoc]
  erw [← NatTrans.comp_app, Bundle.π_slotTwist]
  exact NatTrans.congr_app (V.π_slotTwist F e) (t+d)

lemma square (f : On [] (re V d e) (re V d' e'))
    (t) (g : t+d+e ⟶ t+d'+e') (h : f.hom.app t = V.obj.map g) (F) :
    (f.ar F .nil).app t ≫ (slot V d' e' F t).hom =
      (slot V d e F t).hom ≫ (V.slot F).map g := by
  rw [← cancel_epi (((re V d e).π F).app t), π_slot_assoc, ← Category.assoc,
    ← NatTrans.comp_app, f.π_ar, NatTrans.comp_app, Category.assoc, π_slot]
  erw [h]
  exact (V.π F).naturality g

lemma goes (f : On [] (re V d e) (re V d' e'))
    (hd : d ≤ d') (he : e ≤ e')
    (h : f.hom = twLE (twLE (𝟙 V.obj) he) hd) (t) :
    ∃ g : t+d+e ⟶ t+d'+e', f.hom.app t = V.obj.map g := by
  rw [h, twLE_app, twLE_app, NatTrans.id_app, Category.id_comp]
  exact ⟨_, (V.obj.map_comp _ _).symm⟩

lemma dies (f : On [] (re V d e) (re V d' e'))
    (hd : d ≤ d') (he : e ≤ e')
    (h : f.hom = twLE (twLE (𝟙 V.obj) he) hd)
    (t F)
    (hv : ∀ g : t+d+e ⟶ t+d'+e', locD.map ((V.slot F).map g) = 0) :
    locD.map ((f.ar F .nil).app t) = 0 := by
  obtain ⟨g,hg⟩ := goes f hd he h t
  rw [← cancel_mono (locD.map (slot V d' e' F t).hom), ← locD.map_comp,
    square f t g hg, locD.map_comp, hv, comp_zero, zero_comp]

end TwistTwice


variable [LinearOrder ι] {I J : Finset ι} {g : S.Tri J} {a : ℕ → ι → Cut T}

namespace Eval.Stairs
variable {G : PGrid S (CochainComplex C ℤ) I J}
    {E : Eval G (NegSys.const V g)} (r : E.Stairs a)

variable {j : ℕ}

abbrev lastBill := r.bill J.card le_rfl

abbrev peak := r.lastBill.span (Finset.Subset.refl _)

abbrev step (hj : j ≤ J.card) := (r.bill j hj).span (prefn_subset I j)

abbrev peakF := (r.lastBill.fwd (Finset.Subset.refl _)).hom.app 0
abbrev stepF (hj : j ≤ J.card) := ((r.bill j hj).fwd (prefn_subset I j)).hom.app 0

abbrev rise (hj : j ≤ J.card) : Link [] r.peak (r.step hj) :=
  r.lastBill.link (r.bill j hj) (r.mono hj) (Finset.Subset.refl _) (prefn_subset I j)

abbrev stride (hj : j < J.card) : Link [] (r.step hj) (r.step hj.le) :=
  (r.bill (j+1) hj).link (r.bill j hj.le) (r.mono (by omega)) (prefn_subset I (j+1))
    (prefn_mono _ (by omega))

lemma peak_back : QuasiIso (r.peak.back.hom.app 0) :=
  r.peak.quasiIso_back _ fun i hi => by
    rw [zero_add]
    have h := r.pad.final i hi
    simp only [sub_eq_add_neg] at h
    exact h

lemma pair_comp (hj : j < J.card) :
    (r.rise hj).pair.comp (r.stride hj).pair = (r.rise hj.le).pair :=
  r.lastBill.pair_comp ..

lemma stride_pad (hj : j < J.card) {i} (hi : i ∈ J) (idx_eq : idx J i = j) :
    locD.map (((r.stride hj).scalar.v hi).hom.app (S.prev J i)) = 0 := by
  refine TwistTwice.dies (V := V) ((r.stride hj).scalar.v hi) ((r.stride hj).le i)
    (neg_le_neg_iff.mpr (r.mono (show j ≤ j+1 by omega) i)) ?_ _ [] ?_
  · rw [Link.scalar_v]
    congr 1
    exact Bill.rise_v ..
  · rw [← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact r.pad.vanish hj i hi idx_eq

lemma riseF (hj : j ≤ J.card) :
    ((r.rise hj).pair.map .nil).hom.app 0 ≫ r.stepF hj = r.peakF :=
  NatTrans.congr_app (Bill.fwd_link ..) 0

lemma sync (x : locD.obj (G.base.tuple.obj.obj 0) ⟶ locD.obj (V.obj.obj 0))
    (h : locD.map (E.back.hom.app 0) ≫ x = locD.map (E.fwd.hom.app 0)) :
    locD.map (r.peak.back.hom.app 0) ≫ x = locD.map r.peakF := by
  have s : ((r.lastBill.basic.pair.map .nil).hom ≫ E.back.hom).app 0 =
      r.peak.back.hom.app 0 := NatTrans.congr_app r.lastBill.basic_back _
  erw [← s, NatTrans.comp_app, locD.map_comp, Category.assoc, h,
    ← locD.map_comp, ← NatTrans.comp_app, r.lastBill.basic_fwd]

end Eval.Stairs

namespace Coeval.Stairs
variable {G : NGrid S (CochainComplex C ℤ) I J}
    {E : Coeval G (PosSys.const V g)} (r : E.Stairs a)

variable {j : ℕ}

abbrev lastBill := r.bill J.card le_rfl

abbrev peak := r.lastBill.span (Finset.Subset.refl _)

abbrev step (hj : j ≤ J.card) := (r.bill j hj).span (prefn_subset I j)

abbrev peakF := (r.lastBill.fwd (Finset.Subset.refl _)).hom.app 0
abbrev stepF (hj : j ≤ J.card) := ((r.bill j hj).fwd (prefn_subset I j)).hom.app 0

abbrev rise (hj : j ≤ J.card) : Link [] (r.step hj) r.peak :=
  r.lastBill.link (r.bill j hj) (r.mono hj) (Finset.Subset.refl _) (prefn_subset I j)

abbrev stride (hj : j < J.card) : Link [] (r.step hj.le) (r.step hj) :=
  (r.bill (j+1) hj).link (r.bill j hj.le) (r.mono (by omega)) (prefn_subset I (j+1))
    (prefn_mono _ (by omega))

lemma peak_back : QuasiIso (r.peak.back.hom.app 0) :=
  r.peak.quasiIso_back _ fun i hi => by
    rw [zero_add]
    have h := r.pad.final i hi
    exact h

lemma pair_comp (hj : j < J.card) :
    (r.stride hj).pair.comp (r.rise hj).pair = (r.rise hj.le).pair :=
  r.lastBill.pair_comp ..

lemma stride_pad (hj : j < J.card) (y : Faces J) :
    locD.map ((((r.stride hj).scalar.v (apex_in y)).ar (rays y) .nil).app 0) = 0 := by
  refine TwistTwice.dies (V := V) ((r.stride hj).scalar.v (apex_in y))
    ((r.stride hj).le _) (r.mono (show j ≤ j+1 by omega) (apex y)) ?_ _ _ ?_
  · rw [Link.scalar_v]
    congr 1
    exact Bill.rise_v ..
  · rw [zero_add, zero_add]
    exact r.pad.vanish hj y

lemma riseF (hj : j ≤ J.card) :
    r.stepF hj ≫ ((r.rise hj).pair.map .nil).hom.app 0 = r.peakF :=
  NatTrans.congr_app (Bill.fwd_link ..) 0

lemma sync (x : locD.obj (V.obj.obj 0) ⟶ locD.obj (G.base.tuple.obj.obj 0))
    (h : x ≫ locD.map (E.back.hom.app 0) = locD.map (E.fwd.hom.app 0)) :
    x ≫ locD.map (r.peak.back.hom.app 0) = locD.map r.peakF := by
  have s : (E.back.hom ≫ (r.lastBill.basic.pair.map .nil).hom).app 0 =
      r.peak.back.hom.app 0 := NatTrans.congr_app r.lastBill.basic_back _
  erw [← s, NatTrans.comp_app, locD.map_comp, ← Category.assoc, h,
    ← locD.map_comp, ← NatTrans.comp_app, r.lastBill.basic_fwd]

end Coeval.Stairs

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer

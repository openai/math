module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Till.Cross
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Atlas.Feedback
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pelican.Drip
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Collect

/-!
# Reading tickets and cash using the cache bridge

Suppose our dressed pin data feed back to the original cues at a
Pelican. The charged cash families there are enhanced and isomorphic
to the quoted families (after shifting along the bridge). Then the
dressed coupons show the required forms.

Moreover the tap at a submask can be priced as a smaller cash family:
we assume “split lighting” at the cache, and epimorphy from Pelican
after precomposition with bridge. Work enhanced to match up the
taps; only then read at objects.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

open LatticeModifications

open _root_.CategoryTheory DG Cache Bill Stitch Mountain Atlas Carousel Pelican

-- Keep definitional comparisons of enhanced maps from reducing arrows.
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
attribute [local irreducible] postMap preMap atV

lemma coated {W : TriCat.{0}} {F : W ⥤ W} {a b : Bow W} (c : CoatsBow F a b)
    {u v : W} (q : u ⟶ v) : Sq (b.act q) (F.map (a.act q)) := by
  obtain ⟨i,j,h⟩ := c
  refine ⟨i.app _,j.app _,?_⟩
  unfold Bow.act
  change _ ≫ j.hom.app _ = i.hom.app _ ≫ _
  erw [Category.assoc,h,← Category.assoc, i.hom.naturality, Functor.comp_map,
    F.map_comp, Category.assoc]

variable {M : Type} {K : DGCat.{0}} {X Y : Cast} {t : ℚ}

private lemma sq_cash {W : Type} [SmallCategory W] {r s : Cache.Row M W} (i : r ≅ s) (m) :
    Sq (r.cash m) (s.cash m) :=
  ⟨Row.srcIso i,Row.tgtIso i,i.hom.comm _⟩

/-- Use one cue, at Ω. -/
abbrev clapper (Ω : M) (r : Cache.Row M K.Obj) (taps : M → (r.tgt ⟶ r.tgt)) :
    Clapper M K :=
  ⟨_,_,r.cash Ω,taps⟩

variable {Ω : M} {r : Cache.Row M K.Obj} {taps : M → (r.tgt ⟶ r.tgt)}
  {T : Act K X.base.C X.base.C} {S : Act K X.base.C Y.base.C}
  {L : X.O.Coef ⥤ Y.O.Act} {D : Duplex M X Y t}
  {fx : X.base.C ⟶ X.base.C} {fy : Y.base.C ⟶ Y.base.C}
  {C : DGCat.{0}}
  {s : Enh X.base.C C} {b : Enh C X.base.C}

variable (f : Feedback (clapper Ω r taps) T S L fx.h fy.h D)
include f

lemma ticket [Stable C] {n : Nick M C C}
    (i : r.map T.h ≅ ((n.pre s).post b)) {u v : X.base.C.Obj} (q : u ⟶ v) :
    Sq (D.pin.bow.act q)
      ((DMap.mk b ≫ fx).h.map ((cashBow Ω n).act ((DMap.mk s).h.map q))) := by
  have coupon : Sq (T.h.map (r.cash Ω)) (postMap b (preMap s (n.cash Ω))) :=
    sq_cash i Ω
  have e := coupon.cross_left q
  rw [cross_post,cross_pre] at e
  have src := Sq.nat (DMap.hMk s).symm q
  have h := e.trans ((src.cross_right (n.cash Ω)).map b.h)
  have k := h.trans (Sq.nat (DMap.hMk b).symm _)
  apply Sq.trans (coated f.ticket q)
  refine (k.map fx.h).trans ?_
  exact Sq.nat (DMap.hComp (DMap.mk b) fx).symm _

lemma edge {n : Nick M C Y.base.C}
    (i : r.map S.h ≅ n.pre s) (v : X.base.C.Obj) :
    Sq (D.pin.β.app v) (fy.h.map (atV (n.cash Ω) ((DMap.mk s).obj v))) := by
  obtain ⟨w,l,k,-⟩ := f.cash v
  have g : Sq (D.pin.β.app v) (fy.h.map (atV (S.h.map (r.cash Ω)) v)) := ⟨w,l,k⟩
  apply g.trans
  apply Sq.map
  have h : Sq (S.h.map (r.cash Ω)) (preMap s (n.cash Ω)) :=
    sq_cash i Ω
  have e := h.eval v
  rw [atV_preMap] at e
  let j := (DMap.objMk s v).symm
  exact e.trans (Sq.move _ j)

variable [GeneralizedBooleanAlgebra M]

lemma shard {n : Nick M C Y.base.C}
    (i : r.map S.h ≅ n.pre s)
    (u : Thorough (n.pre s))
    {m : M} {lot : Enh C Y.base.C}
    (tap : Drip r m (taps m)) {j : n.tgt ⟶ n.tgt}
    (p : Drip n m j) (lit : Cut j lot)
    (v : X.base.C.Obj) :
    Cut ((D.pin.tap m).app v) (fy.obj (lot.h.obj ((DMap.mk s).obj v))) := by
  have k : Drip (n.pre s) m (preMap s j) := by
    intro a
    change preMap s (n.cash a) ≫ _ = preMap s (n.cash _)
    rw [← preMap_comp, p]
  have g : Cut (S.h.map (taps m)) (lot.comp s) :=
    (lit.pre s).pull (Row.tgtIso i) (u.transport i (tap.map S.h) k)
  obtain ⟨_,w,_,z⟩ := f.cash v
  have shard := (g.eval v).iso (lot.h.mapIso (DMap.objMk s v).symm)
  exact (shard.map fy.h).pull w (z m)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Till

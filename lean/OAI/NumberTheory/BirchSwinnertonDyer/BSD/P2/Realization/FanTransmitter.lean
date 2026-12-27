module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Fan
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.JetsTransmitter
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.MatrixRectangle

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.ExtendRectangle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Reps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Stamp

/-!
# A transmitter and rectangle compatibility

If a unary wire shift is transmitted by actual maps on the rectangle diagrams,
its broadcast to the seam system extends those same maps (after reduction).
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory SharedCat Log P3 AxBlock Twist
attribute [local instance 2000] Preorder.smallCategory

variable {R : Realization} {I : Type} [Finite I]
variable {x : ℝ} {d : Pole}
variable {B : AxBlock ℝ I} {i : I}

/-- Fee tuple for a unary shift. -/
public abbrev singleFee (i : I) (d : Pole) : I → Pole :=
  (Twist.unary (S := Seam) i d).pole

public lemma owes_rect (hi : B.k i = x)
    {a b} (h : a + singleFee i d ≤ b) :
    Owes x d (Box.window R.ref B.k a : R.Rect) (Box.window R.ref B.k b) := by
  subst x
  refine ⟨by simpa [singleFee] using h i, fun y ne => ?_⟩
  by_cases hy : y ∈ Set.range B.k
  · obtain ⟨j,rfl⟩ := hy
    have hji : j ≠ i := by rintro rfl; exact ne rfl
    simpa [singleFee,hji] using h j
  · simp [Box.window_miss,hy]

variable [R.World]
namespace Transmitter
variable (T : R.Transmitter x d)

/-- Saturated map on the supported rectangle diagram. -/
@[expose] public def deck (hi : B.k i = x) :
    Sat (R.rectDeck B) (R.rectDeck B) (singleFee i d) where
  app a b h :=
    T.over (B.range_subset ⟨i,hi⟩) ((Box.window_live B.k a).trans B.range_subset)
      ((Box.window_live B.k b).trans B.range_subset) (owes_rect hi h)
  pre f h := Proj.Hom.raw_ext (T.pre (Box.window_mono B.k f.le) (owes_rect hi h))
  post h f := Proj.Hom.raw_ext (T.post (owes_rect hi h) (Box.window_mono B.k f.le))

public lemma deck_raw (hi : B.k i = x) (a b) (h) :
    ((T.deck hi).app a b h).raw = T.app _ _ (owes_rect hi h) := rfl

variable [LinearOrder I] (m : ℕ) [NeZero m] (hi : B.k i = x)

/-- Candidate rectangular compatibility. -/
private def Compat
    (g : Sat ((R.framem m).mat B) ((R.framem m).mat B) (.unary i d)) : Prop :=
  ∀ a b (h : a + singleFee i d ≤ b),
    (R.rectIsom m B a).inv ≫ g.Γ.app _ _ (rects_add_le h) =
      (reps _).map ((R.reduceOver m B.s).map ((T.deck hi).app a b h)) ≫ (R.rectIsom m B b).inv

private theorem exists_compat : ∃ g, T.Compat m hi g := by
  let e := R.rectΓm m B
  obtain ⟨g,hg⟩ := (R.rect_bijective_mod m B (singleFee i d)).2
    ((((T.deck hi).map _).append e.inv).prepend e.hom)
  let sh := (R.framem m).isSheaf B
  obtain ⟨g,rfl⟩ := sh.sat_lift sh g
  refine ⟨g, fun a b h => ?_⟩
  change (R.rectIsom m B a).inv ≫ g.Γ.rect.app a b h = _
  rw [hg]
  change _ ≫ (R.rectIsom m B a).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  rfl

end Transmitter

namespace Transmitter
variable (T : R.Transmitter x d) (m : ℕ) [NeZero m] (hi : B.k i = x)

private lemma stamp_ap {p q : Pole} (h : p + d ≤ q) {a b : I → Pole}
    (k : a + singleFee i d ≤ b)
    (e : Box.single x p = Box.window R.ref B.k a)
    (e' : Box.single x q = Box.window R.ref B.k b)
    (v : Vec ((R.sWire x).obj p)) :
    (R.stamp hi e v).ap ((T.deck hi).app a b k) =
      R.stamp hi e' (v.ap (T.unary.app p q h)) := by
  apply Vec.ext
  apply Proj.Hom.raw_ext
  change (v.hom.raw ≫ Box.inc R.rectW e.le) ≫ T.app _ _ (owes_rect hi k) =
    (v.hom.raw ≫ T.app _ _ (owes_single h)) ≫ Box.inc _ e'.le
  rw [Category.assoc, T.pre, Category.assoc, T.post]

variable [LinearOrder I]

set_option backward.isDefEq.respectTransparency false in
omit [LinearOrder I] in
private lemma Compat.rectPt {g} (c : T.Compat m hi g)
    (a b) (h : a + singleFee i d ≤ b) (v) :
    g.pt (R.rectPtm m B a v) ≤ R.rectPtm m B b
      (v.ap ((R.reduceOver m B.s).map ((T.deck hi).app a b h))) := by
  rw [g.pt_le_iff]
  refine ⟨rects_add_le h, ?_⟩
  change ((v.push (reps _)).ap (R.rectIsom m B a).inv).ap (g.Γ.app _ _ (rects_add_le h)) = _
  rw [← Vec.ap_comp, c, Vec.ap_comp, Vec.push_ap]
  rfl

private theorem fan_compat : T.Compat m hi (R.fan T.unary m B i) := by
  obtain ⟨g,hg⟩ := T.exists_compat m hi
  suffices (R.wireTxn m B i hi).Rel T.unary g by
    rw [R.fan_unique T.unary m hi g this]
    exact hg
  refine (R.wireTxn m B i hi).rel_of_pt (fun _ => Vec.span_univ _) (fun p v => ?_)
  have k : R.spotlight i p + singleFee i d ≤ R.spotlight i (p+d) :=
    (spotMap_fee (S := Seam) R.ref i (p := p) (d := d) le_rfl).1
  rw [R.wireTxn_rect m hi (R.spotlight_box hi p),
      R.wireTxn_rect m hi (R.spotlight_box hi (p+d))]
  apply (Compat.rectPt T m hi hg _ _ k _).trans
  rw [Vec.push_ap,T.stamp_ap hi le_rfl k _ (R.spotlight_box hi _)]

/-- The fan and deck shifts match through the rectangle isomorphism,
after reducing the latter modulo `m`. -/
public theorem fan_rect (a b) (h : a + singleFee i d ≤ b) :
    (R.fan T.unary m B i).Γ.app _ _ (rects_add_le h) ≫ (R.rectIsom m B b).hom =
      (R.rectIsom m B a).hom ≫ (reps _).map ((R.reduceOver m B.s).map ((T.deck hi).app a b h)) := by
  rw [← cancel_epi (R.rectIsom m B a).inv, Iso.inv_hom_id_assoc, ← Category.assoc,
    T.fan_compat m hi a b h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Transmitter
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

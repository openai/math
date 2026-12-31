module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# Two basic pricing principles

* Perspective between two neutral summands preserves even infinite price.
  In particular a neutral graph isomorphism between neutral intervals is
  price-preserving.
* For a fixed constraint and varying neutral summand, the cheapest price
  for containing the part of the constraint in the summand (with positive
  penalty on size) has a superadditivity property.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution.Price

open ArithmeticIntersections.Packet
open scoped Pointwise

variable {S : Space} {p : Cut S → EReal}

theorem Core.perspective {A B X : Cut S} (h : Core p)
    (hA : p A = 0) (hB : p B = 0) (hi : p (A ⊓ B) = 0) (hs : p (A ⊔ B) = 0)
    (hX : A ≤ X) (hX' : X ≤ A ⊔ B) :
    p (X ⊓ B) = p X := by
  apply le_antisymm
  · have := h.submod X B
    rw [show X ⊔ B = A ⊔ B from le_antisymm (sup_le hX' le_sup_right) (sup_le_sup hX le_rfl),
      hs, hB, zero_add, add_zero] at this
    exact this
  · have := h.submod A (X ⊓ B)
    rw [← inf_assoc, inf_eq_left.mpr hX, hi, add_zero, hA, zero_add,
      inf_comm, ← sup_inf_assoc_of_le _ hX, inf_eq_right.mpr hX', inf_comm] at this
    exact this

section Iso
open Cut

variable {I J : Ivl S} {R X : Cut S}

private theorem iso_meet (r : R.Iso I J) :
    (⊥ : Cut S).prod J.hi ⊓ R = (⊥ : Cut S).prod J.lo := by
  apply le_antisymm
  · intro x hx
    obtain ⟨⟨hx, _⟩, hx'⟩ := hx
    refine ⟨hx, ?_⟩
    rw [← r.mulVal, mem_mulVal]
    rwa [← (show x.fst = 0 from hx), Pt.pair_eta]
  · exact le_inf (prod_mono le_rfl J.le) (prod_le.mpr ⟨bot_le, r.mulVal.ge⟩)

private theorem iso_join (r : R.Iso I J) :
    (⊥ : Cut S).prod J.hi ⊔ R = I.hi.prod J.hi := by
  refine le_antisymm (sup_le (prod_mono bot_le le_rfl) r.rel.2) ?_
  intro x hx
  obtain ⟨z, hz⟩ := r.hom.exists_output hx.1
  apply mem_sup.mpr
  refine ⟨x - x.fst.pair z, ⟨?_, ?_⟩, x.fst.pair z, hz, sub_add_cancel ..⟩
  · simp
  · exact sub_mem hx.2 (r.rel.2 hz).2

private theorem iso_slice (r : R.Iso I J) (hx : I.Has X) :
    X.prod J.hi ⊓ R = I.hi.prod (R.image X) ⊓ R := by
  apply le_antisymm
  · rintro x ⟨hx', hx''⟩
    exact ⟨⟨hx.2 hx'.1, mem_image.mpr ⟨x.fst, hx'.1, by rwa [Pt.pair_eta]⟩⟩, hx''⟩
  · rintro x ⟨hx', hx''⟩
    refine ⟨⟨?_, (r.rel.2 hx'').2⟩, hx''⟩
    rw [← r.rev_image_image hx]
    exact mem_image.mpr ⟨x.snd, hx'.2, mem_rev.mpr (by simpa using hx'')⟩

theorem Core.image (h : Core p) (r : R.Iso I J) (hx : I.Has X)
    (hr : p R = 0) (hi : p I.lo = 0) (hi' : p I.hi = 0) (hj : p J.lo = 0)
    (hj' : p J.hi = 0) :
    p (R.image X) = p X := by
  have em := congrArg Cut.rev (iso_meet r.rev)
  have ej := congrArg Cut.rev (iso_join r.rev)
  rw [rev_inf, rev_prod, rev_rev, rev_prod] at em
  rw [rev_sup, rev_prod, rev_rev, rev_prod] at ej
  have hs : p (I.hi.prod (R.image X) ⊓ R) = p (I.hi.prod (R.image X)) :=
    h.perspective (A := I.hi.prod ⊥) (by rw [h.prod, hi', h.bot, add_zero]) hr
      (by rw [em, h.prod, hi, h.bot, add_zero]) (by rw [ej, h.prod, hi', hj', add_zero])
      (prod_mono le_rfl bot_le)
      (by rw [ej]; exact prod_mono le_rfl (r.rel.has_image X).2)
  rw [← iso_slice r hx, h.prod, hi', zero_add] at hs
  have hs' : p (X.prod J.hi ⊓ R) = p (X.prod J.hi) :=
    h.perspective (A := (⊥ : Cut S).prod J.hi) (by rw [h.prod, h.bot, hj', add_zero]) hr
      (by rw [iso_meet r, h.prod, h.bot, hj, add_zero]) (by rw [iso_join r, h.prod, hi', hj', add_zero])
      (prod_mono bot_le le_rfl) (by rw [iso_join r]; exact prod_mono hx.2 le_rfl)
  rw [← hs, hs', h.prod, hj', add_zero]

end Iso

/-- Cost lower bound for containing X, including penalty for size in the
interval over denominator O. We use real-valued lower bounds in all
calculations, not presupposing even finiteness. -/
def Bid (p : Cut S → EReal) (r : ℝ) (O X : Cut S) (a : ℝ) : Prop :=
  ∀ ⦃E⦄, X ≤ E → ((a - r * (E.rk - O.rk) : ℝ) : EReal) ≤ p E

variable {r a : ℝ} {O X : Cut S}

theorem Bid.mono (h : Bid p r O X a) {Y} (xy : X ≤ Y) : Bid p r O Y a :=
  fun _ he => h (xy.trans he)

theorem Bid.down (h : Bid p r O X a) {b} (ba : b ≤ a) : Bid p r O X b :=
  fun _ he => (EReal.coe_le_coe_iff.mpr (sub_le_sub ba le_rfl)).trans (h he)

theorem Sound.zero_bid {g u C} (h : Sound p g u C)
    (hr : C ≤ r) (ho : Apart u O) (ho' : g.Flat O) : Bid p r O O 0 := by
  intro E he
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h.lower ho ho' he)
  rw [zero_sub, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (Cut.rk_mono he)))

/-- Grade E along a neutral packet summand T. -/
theorem Core.grade (h : Core p)
    {E T : Cut S} (ht : p T = 0) {a b : ℝ}
    (hx : ((a - r * ((E ⊓ T).rk - O.rk) : ℝ) : EReal) ≤ p (E ⊓ T))
    (hy : ((b - r * ((E ⊔ T).rk - T.rk) : ℝ) : EReal) ≤ p (E ⊔ T)) :
    ((a + b - r * (E.rk - O.rk) : ℝ) : EReal) ≤ p E := by
  have := (add_le_add hy hx).trans (h.submod E T)
  rw [ht, add_zero, ← EReal.coe_add, Cut.rk_sup] at this
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) this
  exact le_of_eq (by ring)

theorem Core.bid_test (h : Core p)
    {T} (ht : p T = 0) (h0 : Bid p r T T 0) (xt : X ≤ T)
    (htest : ∀ E, X ≤ E → E ≤ T → ((a - r * (E.rk - O.rk) : ℝ) : EReal) ≤ p E) :
    Bid p r O X a := by
  intro E he
  convert h.grade ht (htest (E ⊓ T) (le_inf he xt) inf_le_right) (h0 le_sup_right)
    using 1
  rw [add_zero]

/-- Join superadditivity on neutral summands Y, Z; we pay a tax
only for their overlap. -/
theorem Core.bid_sup (h : Core p)
    {Y Z} (hy : p Y = 0) (hz : p Z = 0) (h0 : Bid p r (Y ⊔ Z) (Y ⊔ Z) 0)
    {b} (hb : Bid p r O (X ⊓ Y) a) (hb' : Bid p r O (X ⊓ Z) b) :
    Bid p r O (X ⊓ (Y ⊔ Z)) (a + b - r * ((Y ⊓ Z).rk - O.rk)) := by
  intro E he
  rw [add_sub_assoc]
  refine h.grade hy (hb (le_inf ((inf_le_inf le_rfl le_sup_left).trans he) inf_le_right)) ?_
  have residual :
      ((r * ((Y ⊔ Z).rk - Z.rk) - r * ((E ⊔ Y ⊔ Z).rk - Z.rk) : ℝ) : EReal) ≤
        p (E ⊔ Y ⊔ Z) :=
    le_trans (EReal.coe_le_coe_iff.mpr (le_of_eq (by ring)))
      (h0 (sup_le_sup le_sup_right le_rfl))
  have xy : X ⊓ Z ≤ (E ⊔ Y) ⊓ Z :=
    le_inf (((inf_le_inf le_rfl le_sup_right).trans he).trans le_sup_left) inf_le_right
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h.grade hz (hb' xy) residual)
  rw [Cut.rk_sup Y Z]
  exact le_of_eq (by ring)

theorem Bid.rebase (h : Bid p r O X a) (B) :
    Bid p r B X (a + r * (O.rk - B.rk)) := by
  intro E xe
  exact le_trans (EReal.coe_le_coe_iff.mpr (le_of_eq (by ring))) (h xe)

theorem Core.bid_grade (h : Core p)
    {T} (ht : p T = 0) {b}
    (hi : Bid p r (O ⊓ T) (X ⊓ T) a) (hs : Bid p r (O ⊔ T) (X ⊔ T) b) :
    Bid p r O X (a + b) := by
  intro E xe
  refine le_trans (EReal.coe_le_coe_iff.mpr ?_) (h.grade ht
    (hi (inf_le_inf xe le_rfl)) (hs.rebase T (sup_le_sup xe le_rfl)))
  rw [Cut.rk_sup O T]
  exact le_of_eq (by ring)

/-- A bid after projecting modulo T costs only the penalty rate times
the overlap of the old denominator O lost in that projection. -/
theorem Core.bid_project (h : Core p)
    {T} (ht : p T = 0)
    (hi : Bid p r (O ⊓ T) (X ⊓ T) 0) (hs : Bid p r T (X ⊔ T) a) :
    Bid p r O X (a - r * O.gap T) := by
  apply (h.bid_grade ht hi (hs.rebase (O ⊔ T))).down
  rw [Cut.gap_eq]
  exact le_of_eq (by ring)

theorem Core.bid_image (h : Core p)
    {I J : Ivl S} {R : Cut S} (f : R.Iso I J) (hx : I.Has X)
    (hr : p R = 0) (hi : p I.lo = 0) (hi' : p I.hi = 0)
    (hj : p J.lo = 0) (hj' : p J.hi = 0)
    (h0 : Bid p r I.hi I.hi 0)
    (hb : Bid p r J.lo (R.image X) a) :
    Bid p r I.lo X a := by
  apply h.bid_test hi' h0 hx.2
  intro E xe ei
  have hE : I.Has E := ⟨hx.1.trans xe, ei⟩
  rw [← h.image f hE hr hi hi' hj hj']
  change ((a - r * I.size E : ℝ) : EReal) ≤ _
  rw [← f.size_image hE]
  exact hb (Cut.image_mono_right xe)

end OAI.NumberTheory.Langlands.BlochKato.Convolution.Price

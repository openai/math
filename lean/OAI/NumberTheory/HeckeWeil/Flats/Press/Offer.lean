module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Sale
import OAI.Algebra.Order.MultiplicationBounds

/-! Sheets from the stamp form. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Tile

open scoped Classical

variable {g : Shape} {k : ℕ} {D J : Type} {cap : ℕ}

/-- At `s` prepare supply data for the stamp. For incident supplies, use a pin at `s`. -/
def pickup (z : Key g cap) (s : g.S) (y : Port g.A → ℕ) : Stamp.Load z :=
  fun a => bits _ (y (a, decide (g.market.endpt a true = s)))

lemma pickup_congr (z : Key g cap) (s) {y y' : Port g.A → ℕ}
    (hy : ∀ i p, g.market.endpt i p = s → y (i, p) = y' (i, p)) (a b)
    (ha : g.market.endpt a b = s) :
    pickup z s y a = pickup z s y' a := by
  have h : g.market.endpt a (decide (g.market.endpt a true = s)) = s := by
    by_cases e : g.market.endpt a true = s
    · simp [e]
    · cases b
      · simpa [e]
      · contradiction
  unfold pickup; rw [hy a _ h]

lemma pickup_both (z : Key g cap) (L : Stamp.Load z) (s) :
    pickup z s (fun p => ofBits (L p.1)) = L := funext fun _ => bits_ofBits _

variable (t : Tile g k D J) (F : Stamp.Form g.S g.A t.order.width cap cap)

/-- Site value before summing over copies. -/
def branch (z : Key g cap) (s) (e x) (L : Stamp.Load z) (a : t.Alpha) :=
  t.factor s e a * (F.digit z (t.pins x a) L s : ℤ)

variable [Fintype D]

/-- Construct node tables: old gates at that site times stamp digit, summed over `α`-data
there. -/
def panel : Panel g k D J cap where
  valid := F.valid
  node z s e x y := ∑ a ∈ restricted t.station t.nil s,
    t.branch F z s e x (pickup z s y) a

variable {N L H B : ℕ} (h : Stamp.Sound g.market.listing t.order N L H B F)
include h

lemma panel_ok (hs : t.Small) (z : Key g cap) (hz : F.valid z) :
    Sheet.OK t ((t.panel F).sheet z) where
  bound s e x y := by
    dsimp only [Panel.sheet, panel]
    calc
      _ ≤ ∑ _ ∈ restricted t.station t.nil s, (1 : ℤ) := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
        rw [branch, abs_mul]
        exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (t.factor_small hs ..) (abs_nonneg _)
          ((show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _)
      _ ≤ ∑ _ : t.Alpha, (1 : ℤ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by norm_num)
      _ = _ := by rw [sum_const, t.card_alpha]; simp
  loc {s e e' x x' y y'} he hx hy := by
    dsimp only [Panel.sheet, panel]
    refine sum_congr rfl fun a _ => ?_
    unfold branch
    rw [t.factor_congr s he (fun _ _ => rfl)]
    rw [h.locality s z hz _ _ _ _ (t.pins_congr s hx (fun _ _ => rfl))
      (pickup_congr z s hy)]

/-- Expand out that site's sum at every site (using locality): sheet value is a global sum
over `α`. -/
lemma panel_eval (z : Key g cap) (hz : F.valid z) (e x) :
    ((t.panel F).sheet z).eval e x =
      ∑ a : t.Alpha, t.eval e (t.digits a) * ∑ l : Stamp.Load z,
        ∏ s : g.S, (F.digit z (t.pins x a) l s : ℤ) := by
  unfold Sheet.eval
  dsimp only [Panel.sheet, panel, fee]
  rw [sum_words]
  simp_rw [mul_sum, pickup_both]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [product_sum_restricted]
  · simp_rw [branch, prod_mul_distrib, prod_factor]
  · intro s a a' ha
    unfold branch
    rw [t.factor_congr s (fun _ _ _ => rfl) ha]
    rw [h.locality s z hz _ _ _ _
      (t.pins_congr s (fun _ _ _ _ => rfl) ha)
      (fun _ _ _ => rfl)]

/-- Thus ticket contribution sums old tile (on `α`) times stamp ticket (one summand in stamp
representation of demand). -/
lemma cash_eq (z : Key g cap) (hz : F.valid z) (e x) :
    (t.panel F).cash e x z =
      ∑ a : t.Alpha, (t.eval e (t.digits a) : ℚ) * F.ticket z (t.pins x a) := by
  rw [Panel.cash, ite_eq_left (show (t.panel F).valid z from hz), t.panel_eval F h z hz]
  have cast (s : SignType) : ((s : ℤ) : ℚ) = (s : ℚ) := by cases s <;> simp
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, cast]
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm ..

omit h [Fintype D] in
lemma sum_valid (v : Key g cap → ℚ) (hv : ∀ z, ¬ F.valid z → v z = 0) :
    ∑ z, v z = ∑ z : F.Choice, v z.val := by
  let s : Finset (Key g cap) := {z | F.valid z}
  rw [← sum_subtype s (by simp [s])]
  symm
  exact sum_subset (subset_univ _) fun z _ hn => hv z (by simpa [s] using hn)

/-- Recovering the tile by demand equality, and obtaining balance by charging extra risk for
summing `α` (old tile is ternary). -/
lemma panel_good (hs : t.Small) : (t.panel F).Good N L H B t where
  fair z hz := {
    width := by
      have e := h.widths z hz
      rw [t.mass_order] at e
      exact e
    cost x hx := by
      have e := h.price z hz x (t.quote hx)
      rw [t.mass_order] at e
      dsimp only [fee]
      push_cast
      exact e }
  ok := t.panel_ok F h hs
  total e x hx := by
    rw [t.sum_valid F]
    · simp_rw [fun z : F.Choice => t.cash_eq F h z.val z.property e x]
      rw [sum_comm]
      simp_rw [← mul_sum, h.total, t.ask]
      simp [t.recovery hx]
    · intro z hz; exact ite_eq_right hz
  balance e x := by
    have each (a : t.Alpha) := (h.balance (t.pins x a)).scalar
      (n := 0) (x := (t.eval e (t.digits a) : ℚ))
      (by rw [pow_zero]; exact_mod_cast t.eval_small hs ..)
      (by simp only [mul_zero, Nat.cast_zero, neg_zero]; exact Ent.int _)
    refine (Balance.sum each ?_).transfer ?_
    · rw [t.mass_order, Nat.card_eq_fintype_card, ← card_univ, t.card_alpha,
        Nat.clog_pow 2 _ (by decide : 1 < 2), zero_add, add_mul, one_mul]
      omega
    · intro v
      rw [t.sum_valid F]
      · exact sum_congr rfl fun z _ => congrArg (· * _) (t.cash_eq F h _ z.property e x)
      · intro z hz
        rw [Panel.cash, ite_eq_right (show ¬(t.panel F).valid z from hz), zero_mul]

end Tile

/-- Local rule for producing panels. -/
abbrev Seller (g : Shape) (k : ℕ) (D J : Type) (cap : ℕ) :=
  Tile g k D J → Panel g k D J cap

/-- Seller specification when ternary and capacity sufficient. -/
def Honest {g : Shape} {k : ℕ} {D J : Type} [Fintype D]
    {cap : ℕ} (N L H B : ℕ) (s : Seller g k D J cap) : Prop :=
  ∀ t, t.Small → N * mass t.req ≤ cap → B * mass t.req ≤ cap →
    (s t).Good N L H B t

lemma seller {g : Shape} {k : ℕ} {D : Type} [Fintype D] {N L H B : ℕ}
    (o : Stamp.Offers g.market.listing (Demand k D) N L H B) (J : Type) (cap : ℕ) :
    ∃ s : Seller g k D J cap, Honest N L H B s := by
  have each (t : Tile g k D J) : ∃ p : Panel g k D J cap, t.Small →
      N * mass t.req ≤ cap → B * mass t.req ≤ cap → p.Good N L H B t := by
    by_cases h : (N * mass t.req ≤ cap ∧ B * mass t.req ≤ cap)
    · obtain ⟨F, hF⟩ := o t.order cap cap
        (by rw [t.mass_order]; exact h.1)
        (by rw [t.mass_order]; exact h.2)
      exact ⟨t.panel F, fun hs _ _ => t.panel_good F hF hs⟩
    · exact ⟨⟨fun _ => False, fun _ _ _ _ _ => 0⟩, fun _ a b => (h ⟨a, b⟩).elim⟩
  exact Classical.skolem.mp each

end OAI.NumberTheory.HeckeWeil.Flats.Press

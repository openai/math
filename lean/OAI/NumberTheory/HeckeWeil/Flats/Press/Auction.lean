module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Offer
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Digit
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Facts

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Classical

/-- Data for the simultaneous transaction. -/
structure Auction (g : Shape) (k : ℕ) (D D' B Y J : Type) [AddCommGroup Y]
    (cap : ℕ) where
  row : Packed k D B Y J
  net : Pattern g k D D' B Y
  seller : Seller g k D J cap
  good : row.web.Good
  valid : net.Valid row.graph

variable {g : Shape} {k : ℕ} {D D' B Y J : Type} [AddCommGroup Y] {cap : ℕ}

/-- Risk for arithmetic cut: cable bits `W` plus sum of box risks (total demand `2W`). -/
def risk (N W : ℕ) := W + (N + 1) * (2 * W)

namespace Auction

variable (x : Auction g k D D' B Y J cap)

/-- Transaction panel at box. -/
def panel (b) := x.seller (x.net.tile x.row b)

/-- Ticket vector. -/
abbrev Offers (g : Shape) (B Y : Type) (cap : ℕ) := Box g B Y → Key g cap

/-- Tickets individually valid. -/
def accepts (z : Offers g B Y cap) : Prop :=
  ∀ b, (x.panel b).valid (z b)

/-- Fix tickets. -/
def exchange (z : Offers g B Y cap) : Exchange g k D D' B Y J :=
  ⟨x.row, x.net, fun b => (x.panel b).sheet (z b), x.good, x.valid⟩

section

variable [Fintype D]

/-- Transaction properties in each box. -/
def Backed (N L H T : ℕ) : Prop :=
  ∀ b, (x.panel b).Good N L H T (x.net.tile x.row b)

lemma backed {N L H T : ℕ} (o : Honest N L H T x.seller)
    (small : x.row.Small)
    (mn : ∀ b, N * mass (x.net.tile x.row b).req ≤ cap)
    (mt : ∀ b, T * mass (x.net.tile x.row b).req ≤ cap) :
    x.Backed N L H T :=
  fun b => o _ (x.net.small x.row small b) (mn b) (mt b)

end

variable [Fintype B] [Fintype Y]

/-- Aggregate low counter. -/
def lo (z : Offers g B Y cap) := ∑ b, (z b).lo.val

/-- Aggregate high counter. -/
def hi (z : Offers g B Y cap) := ∑ b, (z b).hi.val

/-- Total exponent change from tickets. -/
def change (z : Offers g B Y cap) : ℤ := ∑ b, (z b).exponent.val

/-- Tickets valid and meet cut. -/
def Wins (budget : ℕ) (z : Offers g B Y cap) : Prop :=
  x.accepts z ∧ lo z ≤ budget ∧ hi z ≤ budget

variable [Fintype D] {N L H T : ℕ} (hx : x.Backed N L H T)
variable (e : B × Y × Vec k → J → ℕ)

/-- Box contributions multiplied. -/
def product (w) (z : Offers g B Y cap) :=
  ∏ b, (x.panel b).cash (exts e b) (x.row.cables w b) (z b)

/-- Global ticket contribution (product summed over old cable assignments). -/
def cash (z : Offers g B Y cap) :=
  ∑ w : x.row.input, x.product e w.val z

lemma fits (w : x.row.input) (b) :
    (x.net.tile x.row b).Fits (x.row.cables w.val b) := by
  intro i d hi
  rw [Tile.req, ite_eq_left hi]
  exact x.row.feed_ok x.good w.property _ _

include hx

lemma product_total (w : x.row.input) :
    ∑ z, x.product e w.val z =
      ∏ b, ((x.net.tile x.row b).eval (exts e b) (x.row.cables w.val b) : ℚ) := by
  simp_rw [← fun b => (hx b).total (exts e b) _ (x.fits w b)]
  rw [prod_sum_grid]
  have eq : grid (fun _ : Box g B Y => (univ : Finset (Key g cap))) = univ := by
    ext; simp
  rw [eq]; rfl

/-- Exact total before cut. -/
lemma total : ∑ z, x.cash e z = (x.row.eval e : ℚ) := by
  rw [x.net.tile_eval x.row x.valid, ← sum_attach x.row.input]
  push_cast
  unfold cash
  rw [sum_comm]
  exact sum_congr rfl fun w _ => x.product_total hx e w

/-- Combined balance certificate. -/
lemma balance : Balance L H (risk N x.row.web.W) lo hi (x.cash e) := by
  refine Balance.sum (m := ∑ b, (N + 1) * mass (x.net.tile x.row b).req)
    (f := fun w : x.row.input => x.product e w.val) (fun w => ?_) ?_
  · exact Balance.pi fun b => (hx b).balance (exts e b) (x.row.cables w.val b)
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Row.card_input,
      Nat.clog_pow 2 _ (by decide),
      ← mul_sum, x.net.sum_req x.row x.valid, x.good.sum_load]
    exact le_refl _

omit hx

/-- Express ticket contribution via the sheets contraction. -/
lemma cash_eq (z) :
    x.cash e z = if x.accepts z
      then 2 ^ change z * (x.row.contract (x.exchange z).sheet e : ℚ)
      else 0 := by
  unfold cash product
  split
  next hz =>
    rw [Row.contract, ← sum_attach x.row.input]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    unfold accepts at hz
    simp only [Panel.cash, hz, ite_true, prod_mul_distrib]
    have pow (s : Finset (Box g B Y)) :
        (2 : ℚ) ^ (∑ b ∈ s, (z b).exponent.val) =
          ∏ b ∈ s, 2 ^ (z b).exponent.val := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih =>
        rw [sum_insert hb, prod_insert hb, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]
    rw [change, pow]
    rfl
  next hz =>
    obtain ⟨b, hb⟩ := not_forall.mp hz
    exact sum_eq_zero fun _ _ => prod_eq_zero (mem_univ b) (ite_eq_right hb)

include hx

variable [Fintype D'] {n : ℕ}

omit [Fintype B] [Fintype Y] [Fintype D'] in
lemma ok (z) (hz : x.accepts z) : (x.exchange z).OK :=
  fun b => (hx b).ok _ (hz b)

/-- Regroup and split digits. -/
lemma rewrite (z) (hz : x.accepts z)
    (digits : ∀ c, ((x.exchange z).batch c).pile * 2 < n) :
    x.cash e z = ∑ i : Cell g B Y → Fin n,
      2 ^ (change z + ↑(∑ c, (i c).val)) *
      (((x.exchange z).raw.digit i).eval ((x.exchange z).nextExt e) : ℚ) := by
  rw [x.cash_eq, ite_eq_left hz]
  have a := (x.exchange z).next (x.ok hx z hz) digits e
  change x.row.contract _ _ = _ at a
  rw [a]
  have eq : grid (fun _ : Cell g B Y => (univ : Finset (Fin n))) = univ := by
    ext; simp
  rw [eq, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

/-- Approximate row by sum over winning tickets and digits of dyadic multiples of new rows. -/
lemma cut (budget goal : ℕ)
    (digits : ∀ z, x.accepts z → ∀ c, ((x.exchange z).batch c).pile * 2 < n)
    (low : goal + risk N x.row.web.W ≤ L * (budget + 1))
    (high : goal + L * risk N x.row.web.W ≤ H * (budget + 1)) :
    Near goal (x.row.eval e : ℚ) (∑ z, if x.Wins budget z then
      ∑ i : Cell g B Y → Fin n,
        2 ^ (change z + ↑(∑ c, (i c).val)) *
        (((x.exchange z).raw.digit i).eval ((x.exchange z).nextExt e) : ℚ)
      else 0) := by
  rw [← x.total hx]
  have h := (x.balance hx e).cut budget low high
  refine Eq.mp (congrArg (Near goal _) (sum_congr rfl ?_)) h
  intro z _
  by_cases hz : x.accepts z
  · rw [x.rewrite hx e z hz (digits z hz)]
    simp only [Wins, hz, true_and]
  · simp [Wins, hz, x.cash_eq]

end OAI.NumberTheory.HeckeWeil.Flats.Press.Auction

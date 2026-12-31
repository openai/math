module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pivot.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim.Pricing.Rational
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Account for a query

After conditioning, a child's score (using the induced book) is to
pay its share of the parent's score, plus a correction involving
discrepancies, plus a charge for any change of rank. We implement
the accounting via an additive slab quantity (debt), based on the
bill and with a linearized rank term.

If at this query the child scores are capped at the parent's, we draw
two conclusions:
* an inequality relating discrepancies at references and at levels,
  with the charge for rank variation giving control of a level discrepancy;
* if the correction has good sign, then the child scores are exact.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : Symbols C} {I : C → Type} {B : C}

section Individual

variable {W : WireSys C} [W.Complete] {T : Trial S I W}

def Book.revenue (b : Book T) (q : Query S I) : ℝ :=
  T.price.pay q.ask.bid.label (b.pick q) + (b.tilt q.ask).bonus (b.pick q)

theorem Book.score_eq_revenue (b : Book T) (q : Query S I) :
    b.score q = b.revenue q + q.ask.bid.rent (rk (b.pick q)) :=
  (add_assoc ..).symm

namespace Pivot

variable {p : Pivot T B}

namespace Budget
variable (d : p.Budget) (b : Book T) (q : Query S I)

/-- Net amount owed to the parent after allowing for linear terms. -/
def debt (s : Slab) : ℝ :=
  d.bill q.ask.bid.label (b.tilt q.ask) (W.ten.lcyl B (b.pick q)) s -
    p.mass s * b.revenue q +
    (2 * q.ask.bid.bonus * rk (b.pick q) - q.ask.bid.rate) * p.excess (b.pick q) s

theorem debt_concat (s t : Slab) (h) :
    d.debt b q (s.concat t h) = d.debt b q s + d.debt b q t := by
  simp only [debt, bill_concat, mass_concat, excess_eq, Slab.diff_concat]
  ring

theorem gain_le_debt : p.gain (b.pick q) ≤ d.debt b q Slab.whole := by
  rw [debt, excess, mass_whole, bin_whole, W.rk_lcyl, sub_self,
    mul_zero, add_zero, le_sub_iff_add_le']
  exact d.le_bill_lcyl _ _ _ (T.rational (b.mem_pick q))

theorem debt_null {s} (hs : p.mass s = 0) : d.debt b q s ≤ 0 := by
  rw [debt, excess, p.bin_zero _ _ hs, hs, zero_mul, zero_mul, sub_self, mul_zero,
    add_zero, sub_zero]
  exact d.bill_null _ _ _ _ ((T.rational (b.mem_pick q)).lcyl B) hs

end Budget

namespace Child

variable {d : p.Budget} {s : Slab}
variable {V : WireSys C} [V.Complete] {T' : Trial S I V}
variable (c : Child d s T') (b : Book T) (q : Query S I)

theorem excess_eq : p.excess (b.pick q) s =
    p.mass s * (rk ((c.book b).pick q) - rk (b.pick q)) := by
  rw [excess, mul_sub, ← c.rank _ ((T.rational (b.mem_pick q)).lcyl B)]
  rfl

theorem debt_variance : d.debt b q s +
      p.mass s * (q.ask.bid.bonus * (rk ((c.book b).pick q) - rk (b.pick q)) ^ 2) ≤
    p.mass s * ((c.book b).score q - b.score q) := by
  have h : d.bill q.ask.bid.label (b.tilt q.ask) (W.ten.lcyl B (b.pick q)) s ≤
      p.mass s * (c.book b).revenue q :=
    c.bill_le b _ q.ask.refs _ ((T.rational (b.mem_pick q)).lcyl B)
  rw [Budget.debt, c.excess_eq, Book.score_eq_revenue, Book.score_eq_revenue,
    Bid.rent, Bid.rent]
  linarith only [h]

theorem debt_le : d.debt b q s ≤ p.mass s * ((c.book b).score q - b.score q) :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (p.mass_nonneg _)
    (mul_nonneg q.ask.bid.positive.le (sq_nonneg _)))) (c.debt_variance b q)

end Child
end Pivot
end Individual

variable {Ω : Type 1} {W : Ω → WireSys C} [∀ t, (W t).Complete]
variable (T : ∀ t, Trial S I (W t)) {t : Ω} {p : Pivot (T t) B}

/-- A budget is funded if it admits children. -/
def Funded (d : p.Budget) : Prop :=
  ∀ s, 0 < p.mass s → ∃ t', Nonempty (Pivot.Child d s (T t'))

/-- Assuming a funded budget, and query score capped across children. -/
structure Cap (d : p.Budget) (b : Book (T t)) (q : Query S I) : Prop where
  funded : Funded T d
  le {s} (hs : 0 < p.mass s) {t'} (c : Pivot.Child d s (T t')) :
    (c.book b).score q ≤ b.score q

namespace Cap

variable {T} {d : p.Budget} {b : Book (T t)} {q : Query S I}
variable (h : Cap T d b q)
include h

theorem debt_nonpos (s) : d.debt b q s ≤ 0 := by
  rcases (p.mass_nonneg s).eq_or_lt with hs | hs
  · exact d.debt_null b q hs.symm
  obtain ⟨_, ⟨c⟩⟩ := h.funded s hs
  exact (c.debt_le b q).trans
    (mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr (h.le hs c)))

theorem gain_le_slab (s : Slab) : p.gain (b.pick q) ≤ d.debt b q s := by
  apply (d.gain_le_debt b q).trans
  change d.debt b q ((Slab.concat ⟨⊥, s.a, bot_le⟩ s rfl).concat ⟨s.b, ⊤, le_top⟩ rfl) ≤ _
  erw [d.debt_concat, d.debt_concat]
  exact (add_le_of_nonpos_right (h.debt_nonpos _)).trans
    (add_le_of_nonpos_left (h.debt_nonpos _))

theorem score_eq (hg : 0 ≤ p.gain (b.pick q))
    {s} (hs : 0 < p.mass s) {t'} (c : Pivot.Child d s (T t')) :
    (c.book b).score q = b.score q :=
  (h.le hs c).antisymm (sub_nonneg.mp (nonneg_of_mul_nonneg_right
    (hg.trans ((h.gain_le_slab s).trans (c.debt_le b q))) hs))

theorem gain_nonpos : p.gain (b.pick q) ≤ 0 :=
  (d.gain_le_debt b q).trans (h.debt_nonpos _)

omit h in
private theorem variance_bound {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 < β) (x r : ℝ) :
    2 * r * (M * x) ≤ M * (β * x ^ 2) + r ^ 2 / β * M := by
  have one : 2 * r * x ≤ β * x ^ 2 + r ^ 2 / β := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hβ]
    linarith only [sq_nonneg (β * x - r)]
  linarith only [mul_le_mul_of_nonneg_left one hM]

theorem gain_excess (s : Slab) (r : ℝ) :
    p.gain (b.pick q) + 2 * r * p.excess (b.pick q) s ≤
      r^2 / q.ask.bid.bonus * p.mass s := by
  rcases (p.mass_nonneg s).eq_or_lt with hs | hs
  · rw [Pivot.excess, p.bin_zero _ _ hs.symm, ← hs, zero_mul, sub_self, mul_zero,
      add_zero, mul_zero]
    exact h.gain_nonpos
  obtain ⟨_, ⟨c⟩⟩ := h.funded s hs
  have hv := (c.debt_variance b q).trans (mul_nonpos_of_nonneg_of_nonpos
    hs.le (sub_nonpos.mpr (h.le hs c)))
  rw [c.excess_eq]
  refine (add_le_add (h.gain_le_slab s) (variance_bound hs.le q.ask.bid.positive _ r)).trans ?_
  rw [← add_assoc]
  exact add_le_of_nonpos_left hv

/-- Narrow pivot estimate. We use the quadratic rank penalty on an
upper bin ending at the top (the bin from a level to infinity).
Completing the square yields

    gain + 2r * (level discrepancy) ≤ allowed

for every level. The flag correction is the integral of level
discrepancy over a range of width 2r; so it too is at most
allowed − gain. Unfolding gain gives the result. -/
theorem narrow {r a : ℝ} (hr : 0 < r) (hs : p.slope.InRange a (a + 2 * r)) :
    (W t).tiltCorrection (b.pick q) p.tilt ≤
      r^2 / q.ask.bid.bonus * (W t).mass B := by
  suffices hh : (W t).flagCorrection (b.pick q) p.slope ≤
      r^2 / q.ask.bid.bonus * (W t).mass B - p.gain (b.pick q) by
    rw [Pivot.gain] at hh
    linarith only [hh]
  apply (W t).flagCorrection_le _ p.l1 (mul_pos zero_lt_two hr) hs
  intro x
  rw [le_sub_iff_add_le', ← p.slope.geE_coe x, ← p.excess_upper]
  refine (h.gain_excess _ _).trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (sq_nonneg _) q.ask.bid.positive.le))
  rw [← p.mass_whole]
  exact (le_add_of_nonneg_left (p.mass_nonneg ⟨⊥, x, bot_le⟩)).trans
    (p.mass_concat _ _ rfl).ge

end Cap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Elim

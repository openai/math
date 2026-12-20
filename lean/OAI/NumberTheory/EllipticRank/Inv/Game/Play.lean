module

public import OAI.NumberTheory.EllipticRank.Inv.Game.Basket
public import OAI.NumberTheory.EllipticRank.Inv.API.Sums

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

abbrev Heights (P : Palette) := P.C.Tok → ℝ

/-- Height debit (discount outputs if applicable). -/
def Trade.debt (t : P.Trade) (h : P.Heights) :=
  t.input.total h - t.payout * t.output.total h

namespace Book

/-- Basket of controlled length. -/
structure Play (B : P.Book) extends B.Basket where
  many : P.s.T ≤ toBasket.count
  count_le : toBasket.count ≤ 2 * P.s.T

namespace Play
variable {B : P.Book} (r : B.Play)

theorem job_size (f) : (r.job f).size ≤ 2 * P.s.T :=
  (r.count_job f).trans r.count_le

theorem sale_size : r.sale.size ≤ 2 * P.s.T :=
  r.count_sale.trans r.count_le

theorem vol_nn : 0 ≤ r.total Trade.vol :=
  dot_nn (fun t _ => t.val.vol_nn)

theorem vol_le : r.total Trade.vol ≤ r.bulk := by
  unfold Basket.bulk; pay

theorem bulk_low : (P.s.T : ℝ) / P.s.M ≤ r.bulk := by
  unfold Basket.bulk; pay [r.many,r.vol_nn]

theorem bulk_one : 1 ≤ r.bulk := by pay [r.bulk_low]

theorem bulk_nn : 0 ≤ r.bulk := zero_le_one.trans r.bulk_one

theorem total_bound {f : P.Trade → ℝ} {a : ℝ} (h : ∀ t, f t ≤ a) :
    r.total f ≤ r.count * a :=
  (dot_le (g := fun _ => a) (fun t _ => h t.val)).trans_eq (by rw [dot_const,nsmul_eq_mul]; rfl)

theorem bulk_high : r.bulk ≤ (P.s.T : ℝ)^2 := by
  unfold Basket.bulk
  pay [r.total_bound Trade.vol_le,r.count_le]

/-- Total height debit. -/
def debts (h : P.Heights) := r.total (fun t => t.debt h)
/-- Total payoff. -/
def earnings (p : P.Table) := r.total (Trade.payoff p)

/-- Payoff beats debit by definite margin for every quote and capped heights. -/
def Threat (E : P.Extra) : Prop :=
  ∀ p h, B.Quoted E p → P.Cap h →
    r.debts h + r.bulk / (P.s.G : ℝ)^2 ≤ r.earnings p

end Play
end Book
end OAI.NumberTheory.EllipticRank.Inv.Palette

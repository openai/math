module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Heat
public import OAI.NumberTheory.EllipticRank.Inv.Route.Deficit
public import OAI.NumberTheory.EllipticRank.Inv.Game.Excess
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Resets

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Book

/-- Rebate probe (not coupon ask). -/
def Job.ask (v) (j : B.Job true) : B.Gen v :=
  ⟨_,B.trade_atom j.tx.property v⟩

namespace Play

variable (r : B.Play)

/-- Rebate probes to heat along. -/
def row (v) := (r.job true).map (Job.ask v)

/-- Row price sum. -/
def quoteRow (p : P.Table) (v) := (r.row v).total (fun i => p.cost v i.val)

/-- Fast-job payoff total. -/
def fast (p : P.Table) := (r.job true).total (fun j => j.trade.payoff p)

theorem fast_eq (p : P.Table) :
    r.fast p = ∑ v, P.K.wt v * (r.quoteRow p none - r.quoteRow p (some v)) := by
  simp only [quoteRow,row,SlotList.total_map]
  simp only [SlotList.total,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  cases (r.job true).slot i; rfl

end Play
end Book

namespace Seal

/-- Target rebate per basket, at reference inputs. Together with predicted cash
it covers deficit cost and frozen reset charges with a definite margin. -/
def target (s : Seal W B) (r : B.Play) (x : State W) :=
  r.burden + (r.bulk / (P.s.G : ℝ)^2) / 2 + P.s.L * s.resets r - s.proceeds r x

variable {s : Seal W B} {r : B.Play} {x y : State W}

theorem Near.target_anti (n : s.Near x) (g : x.w.Gap 0 y.w) (r : B.Play) :
    s.target r y ≤ s.target r x :=
  sub_le_sub le_rfl (n.proceeds_mono g r)

/-- Threat, with burden as debt, forces quoted rebates to meet target with margin. -/
theorem Aligned.target {p} (e : s.Aligned x p) (n : s.Near x)
    (q : B.Quoted E p) (t : r.Threat E) :
    s.target r x + (P.s.T : ℝ)⁻¹ ≤ r.fast p := by
  obtain ⟨h,c,g⟩ := r.priced
  have w := t p h q c
  rw [g,Book.Play.earnings,r.breakdown] at w
  unfold Seal.target Book.Play.fast
  pay [w,e.resets n r,e.proceeds n r,r.bulk_one]

/-- Heat along the current rebate batch. Thus the *raw* wallet rebate
on this batch (bundle with corresponding probe prices) meets scaled target. -/
theorem Near.target_batch (n : s.Near x) (t : r.Threat E)
    {k : ℕ} (lo : P.s.T^12 ≤ k) (hi : k ≤ P.s.T^30) {K I : Shape P.g}
    (b : Bundle P.W (K.prod I))
    (fare : ∀ v, x.w.q.cost v (b.proj 0 P.s.B) = s.fare x (k • (r.row v).bag)) :
    k * s.target r x ≤ x.w.q.rebate P.s.B b := by
  let ray : Ray B := ⟨r.row,fun _ => r.job_size true,k,lo,hi⟩
  let p := n.hot ray
  have h (v) : |k * r.quoteRow p v - x.w.q.cost v (b.proj 0 P.s.B)| ≤
      k / (P.s.T : ℝ)^2 := by rw [fare]; exact n.hot_batch ray v
  have g : s.target r x + (P.s.T : ℝ)⁻¹ ≤ r.fast p :=
    (n.hot_pre ray).aligned.target n (n.hot_quote ray) t
  suffices f : |k * r.fast p - x.w.q.rebate P.s.B b| ≤ k / (P.s.T : ℝ) by
    pay [f,mul_le_mul_of_nonneg_left g (Nat.cast_nonneg k)]

  rw [r.fast_eq,Db.rebate,Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [mul_left_comm (k : ℝ) (P.K.wt _),← mul_sub]
  exact (weighted_bound (r := 2*k / (P.s.T : ℝ)^2) (by pay)
    (fun v => by pay [h none,h (some v)])).trans (by pay)

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

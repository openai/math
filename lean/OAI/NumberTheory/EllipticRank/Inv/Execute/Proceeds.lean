module

public import OAI.NumberTheory.EllipticRank.Inv.Quote.Aligned
public import OAI.NumberTheory.EllipticRank.Inv.Game.Play

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

/-- Coupon value using rate-minus-error, before fee. -/
def Wallet.face (w : P.Wallet) (d : Coupon P.C P.roll) (a : Bundle P.W d.src) :=
  (P.s.L * (wr a - we a) - 2 * P.s.L * d.ask P.supply w.q a - d.S) / (1 + P.s.disc)

namespace Book.Sale
variable (j : B.Sale)

theorem small : B.Small j.x.slots :=
  ⟨j.good.1.trans (by pay),Cabinet.fits_of_lot (B.input j.mem)⟩

theorem small_ask : B.Small (j.x.slots.prod (j.d.noise.slots.map P.C.offer.slot)) := by
  refine ⟨?_,j.small.fits.prod (B.fits_fresh _)⟩
  simp only [slot_simp]
  pay [j.good.1,P.noise_le j.accept]

end Book.Sale

namespace Seal

/-- Face value at reference input. -/
def sale (s : Seal W B) (x : State W) (j : B.Sale) :=
  x.w.face j.d (s.mask.portfolio j.x)

/-- Total reference sale value at state x. -/
def proceeds (s : Seal W B) (r : B.Play) (x : State W) := r.sale.total (s.sale x)

variable {s : Seal W B} {p : P.Table} {x y : State W}

theorem Near.we_small (n : s.Near x) {α} (a : Bundle P.C.tokens α) (h : B.Small a.slots) :
    we (s.mask.portfolio a) ≤ 1 / (P.s.T : ℝ)^400 :=
  (n.ready.total_err h.fits).trans (by pay [h.size])

theorem Aligned.sale (e : s.Aligned x p) (n : s.Near x) (j : B.Sale) :
    j.trade.payoff p ≤ s.sale x j + 1 / (P.s.T : ℝ)^300 := by
  unfold Seal.sale Wallet.face
  change (P.s.L * j.x.l.total p.rkey -
    2 * P.s.L * j.d.ask P.C.offer p j.x - j.d.S) / (1+P.s.disc) ≤ _
  rw [e.ask _ _ j.small_ask]
  pay [e.wr_err n _ j.small,n.we_small _ j.small]

/-- Bounds sales payoff using cold alignment, up to tiny error. -/
theorem Aligned.proceeds (e : s.Aligned x p) (n : s.Near x) (r : B.Play) :
    r.sale.total (fun j => j.trade.payoff p) ≤ s.proceeds r x + 1 / (P.s.T : ℝ)^200 :=
  (sum_add_err (fun i => e.sale n (r.sale.slot i))).trans
    (add_le_add le_rfl (by change (r.sale.size : ℝ) * _ ≤ _; pay [r.sale_size]))

theorem Near.sale_mono (n : s.Near x) (g : x.w.Gap 0 y.w) (j : B.Sale) :
    s.sale x j ≤ s.sale y j := by
  let a := s.mask.portfolio j.x
  have le : j.d.ask P.supply y.w.q a ≤ j.d.ask P.supply x.w.q a := by
    rw [Coupon.ask_eq,Coupon.ask_eq]
    refine Finset.expect_le_expect (fun _ _ => (g.zero_preserves ((P.s.T : ℝ)^300)).cold ?_ ?_)
    · rw [Coupon.slots_saw]
      exact (n.ready.rich j.small.fits).prod (x.w.rich_supply _ _)
    · rw [Coupon.slots_saw]
      have sz : (a.slots.prod (j.d.noise.slots.map P.supply.slot)).size ≤ P.s.M^5 :=
        j.small_ask.size
      pay [sz]
  unfold Seal.sale Wallet.face
  pay [le]

/-- Needn't stabilize asks; they decrease (weakly), so proceeds can only improve. -/
theorem Near.proceeds_mono (n : s.Near x) (g : x.w.Gap 0 y.w) (r : B.Play) :
    s.proceeds r x ≤ s.proceeds r y :=
  Finset.sum_le_sum fun _ _ => n.sale_mono g _

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

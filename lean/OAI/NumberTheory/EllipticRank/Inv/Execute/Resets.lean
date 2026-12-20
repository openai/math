module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Proceeds
public import OAI.NumberTheory.EllipticRank.Inv.Price.Discrepancy

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable {α : Shape P.g}

/-- Frozen reference discrepancy for charging resets. -/
def charge (s : Seal W B) (a b : Bundle P.C.tokens α) :=
  s.base.w.delta (s.mask.portfolio a) (s.mask.portfolio b)

/-- Per-job charge (zero for splits). -/
def jobFee (s : Seal W B) {fast} : B.Job fast → ℝ
  | .reset a b _ => s.charge a b
  | .split .. => 0

/-- Total charge (before L factor) on slow pool. -/
def resets (s : Seal W B) (r : B.Play) := (r.job false).total s.jobFee

variable {a b : Bundle P.C.tokens α} {ha : P.GoodLot a.l} {hb : P.GoodLot b.l}

theorem value_diff (s : Seal W B) (x : State W) (a b : Bundle P.C.tokens α) :
    x.value s.mask (a.diff b) = x.w.q.diff (s.mask.portfolio a) (s.mask.portfolio b) :=
  x.sound.cold_same (s.mask.map_diff ..)

/-- Charge tracks reference discrepancy since reset difference is a calm atom. -/
theorem Near.charge (n : s.Near x) (h : Trade.reset a b ha hb ∈ B.trades) :
    |x.w.delta (s.mask.portfolio a) (s.mask.portfolio b) - s.charge a b| ≤
      1 / (P.s.T : ℝ)^400 := by
  have atom : (a.diff b) ∈ B.atoms none := B.trade_atom h none
  unfold Seal.charge delta
  simp only [← value_diff]
  pay [n.value_le atom s.near_base,s.near_base.value_le atom n]

theorem charge_nn (s : Seal W B) (h : B.Small (a.slots.prod b.slots)) :
    0 ≤ s.charge a b := by
  apply s.base.sound.delta_nn
  exact (s.near_base.ready.has h.fits (by pay [h.size])).of_bag (by simp only [slot_simp])

theorem jobFee_nn (s : Seal W B) {fast} (j : B.Job fast) : 0 ≤ s.jobFee j := by
  cases j with
  | reset _ _ h => exact s.charge_nn (B.small_reset h)
  | split => exact le_refl _

@[simp] theorem jobFee_fast (s : Seal W B) (j : B.Job true) : s.jobFee j = 0 := by cases j; rfl

theorem resets_nn (s : Seal W B) (r : B.Play) : 0 ≤ s.resets r :=
  Finset.sum_nonneg fun _ _ => s.jobFee_nn _

variable {p : P.Table}

theorem Aligned.slow (e : s.Aligned x p) (n : s.Near x) (j : B.Job false) :
    j.trade.payoff p ≤ -P.s.L * s.jobFee j + 1 / (P.s.T : ℝ)^300 := by
  cases j with
  | reset a b h =>
    have g := B.small_reset h
    have ga := g.sub (m := a.slots) (by rw [SlotList.bag_prod]; exact le_self_add)
    have gb := g.sub (m := b.slots) (by rw [SlotList.bag_prod]; exact le_add_self)
    change -P.s.L * (2 * p.diff a b - a.l.total p.rkey - b.l.total p.rkey) ≤
      -P.s.L * s.charge a b + _
    rw [e.diff a b g]
    pay [e.wr_err n _ ga,e.wr_err n _ gb,n.we_small _ ga,n.we_small _ gb,n.charge h]
      unfold [delta]
  | split =>
    change 0 ≤ -P.s.L * 0 + _
    pay

/-- Thus slow-job payoff bounded above by negative charges times L, up to tiny error. -/
theorem Aligned.resets (e : s.Aligned x p) (n : s.Near x) (r : B.Play) :
    (r.job false).total (fun j => j.trade.payoff p) ≤
      -P.s.L * s.resets r + 1 / (P.s.T : ℝ)^200 := by
  unfold Seal.resets SlotList.total
  rw [Finset.mul_sum]
  exact (sum_add_err (fun i => e.slow n ((r.job false).slot i))).trans
    (add_le_add le_rfl (by change ((r.job false).size : ℝ) * _ ≤ _; pay [r.job_size false]))

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

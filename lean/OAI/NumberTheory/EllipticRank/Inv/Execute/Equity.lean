module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Move

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

variable {p : P.Op} {a : Bundle P.W p.shape} {y z : State W} {t : P.Stamp}
variable {tank : ℝ}

namespace Act

variable (g : s.Act x p a y z t)
variable (low : (P.s.T : ℝ)^12 ≤ tank) (vol : p.shape.vol ≤ 2 * tank)
include g low vol

/-- At most additive growth of actual rate-error budgets. -/
theorem we_step :
    we (t.one p.shape) ≤ we a + tank / (P.s.G : ℝ)^60 := by
  rw [we_one]
  pay [low,vol,g.exe.err]

/-- Execution earns actual rebate against potential plus toll, up to fees. -/
theorem post_pot :
    y.pot ≤ x.pot + a.slots.total toll - x.w.q.rebate P.s.B a +
      tank / (P.s.G : ℝ)^60 := by
  pay [g.walk.pot,g.exe.spent,g.free.size,low,vol]

variable (n : s.Near x) (b : s.Frame p.b) (r : s.Frame p.result)
variable (clear : we a ≤ tank / (P.s.G : ℝ)^48)
include n b r clear

/-- Discrepancy increase at most net-risk budget plus fees. -/
theorem delta_step {f} (h : s.Covered p f) :
    y.w.delta (t.one p.shape) p.result ≤
      x.w.delta a p.b + f + tank / (P.s.G : ℝ)^44 := by
  pay [g.exe.delta,h b r n g.alt,low,vol,b.we_low,r.we_low,clear]

/-- One-step equity update for instruction with net-risk charge f:
allow L⋅f and fees; subtract booked earnings (at most reference rebate
on fast; zero on slow). Actual rebate shortfall on fast covered by weight drop. -/
theorem equity {i j : ℕ} (few : j ≤ P.s.l^2) {f} (hf : 0 ≤ f) (h : s.Covered p f)
    {earned : ℝ}
    (gain : (j = i ∧ earned = 0) ∨
      (j = i + 1 ∧ earned ≤ x.w.q.rebate P.s.B p.b)) :
    y.equity j (t.one p.shape) p.result ≤
      x.equity i a p.b + P.s.L * f - earned + tank / (P.s.G : ℝ)^40 := by
  have earn : earned ≤ x.w.q.rebate P.s.B a +
      (P.weight i - P.weight j) * x.w.delta a p.b := by
    rcases gain with ⟨rfl,rfl⟩ | ⟨rfl,gain⟩
    · rw [sub_self,zero_mul,add_zero]
      exact x.sound.rebate_nn _ g.free.has.left _
    · rw [show P.weight i - P.weight (i+1) = (P.s.l : ℝ)^2 by unfold weight; pay]
      exact gain.trans (x.sound.rebate_exchange a _ (g.free.available n b))
  have charge : P.weight j * y.w.delta (t.one p.shape) p.result ≤
      P.weight j * x.w.delta a p.b + P.s.L * f + tank / (P.s.G : ℝ)^42 := by
    pay (products := 2) [g.delta_step low vol n b r clear h,P.weight_le j,weight_low few,hf,low]
  unfold State.equity
  pay [charge,earn,g.post_pot low vol,g.toll_zero,low]

end Act
end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

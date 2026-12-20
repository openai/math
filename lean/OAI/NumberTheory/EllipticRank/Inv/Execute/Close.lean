module

public import OAI.NumberTheory.EllipticRank.Inv.Execute.Run
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Stock
public import OAI.NumberTheory.EllipticRank.Inv.Execute.Redeem

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Inv.Palette
open Gems OAI.NumberTheory.RankCircuits.Flow

variable {P : Palette}

open Wallet
variable {E : P.Extra} {W : Bank E} {B : P.Book}

namespace Seal
variable {s : Seal W B} {x : State W}

open Book.Play
variable {r : B.Play}

variable (s) (σ : r.Schedule)

/-- Initial checkpoint via stocking and schedule budget. -/
theorem seed : s.Checkpoint σ 0 0 0 s.base σ.first := by
  obtain ⟨α,a,b,e,f,h,l⟩ := s.stock σ.first σ.on (by pay [σ.card])
  refine ⟨by simpa using s.base.below_refl,s.base.w.gap_refl,
    holds a b e f ?_ ?_ (by simp)⟩
  · rw [allowance_zero]
    unfold capital
    pay [l,σ.budget,σ.vol,σ.tank_ge]
  · unfold haze
    pay [h,σ.tank_ge]

include s in
/-- A seal rules out a threat: run the scheduled route; at last checkpoint,
collection on redemption bill contradicts allowance shortfall. -/
theorem deny (game : r.Threat E) : False := by
  obtain ⟨σ⟩ := r.schedule
  obtain ⟨x,h⟩ := s.run σ game (s.seed σ) σ.route le_rfl le_rfl σ.runs_le
  have n := h.near le_rfl σ.runs_le
  have g := range_of_route σ.route le_rfl le_rfl
  obtain ⟨b,rep,len,price⟩ := n.redeem r σ.mass (by pay [σ.mass_le]) σ.dues g.on g.card
  have low := n.collect h.gap h.holds σ.runs_le σ.forces_step b (s.frame rep g.on g.card) rep len
  pay [low,price,s.shortfall σ x,g.vol,σ.tank_ge]

end Seal
end OAI.NumberTheory.EllipticRank.Inv.Palette

module

public import OAI.NumberTheory.EllipticRank.Geo.Stake

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open FW Housing
open scoped Stage Layer Shape Rise Classical

variable {p : Stage}

variable (s : Board p)

theorem stake_rough : |stake (scene s) - p.coin| ≤ p.streak*p.N^2 := by
  exact ((value_near s).abs (b:=1/p.N^39) (by rises) (by rises) (by rises)).trans (by rises)

theorem stake_clear (h0 : s.n .fog = 0) :
    |stake (scene s) - p.coin| ≤ p.streak/p.N := by
  have h : Close (1/p.N^57) (stake (scene s)) p.coin :=
    ((valuation s).trans ((s.near_clear h0).mul_left p.scale_pos.le)).widen (by rises)
  exact (h.abs (b:=1/p.N^56) (by rises) (by rises) (by rises)).trans (by rises)

/-- Full-fog lengths specified (stake estimates before NSA transfer). -/
theorem stake_mist (hf : s.n .fog = p.spec) :
    |stake (scene s) - (p.coin - p.streak*s.count)| ≤ p.streak/p.N := by
  have e : stake (scene s) - (p.coin - p.streak*s.count) =
      (stake (scene s) - p.scale*s.price) -
      p.coin * (1 - s.price/p.unit - p.signal*s.count) := by
    unfold Stage.streak Stage.coin
    field_simp [p.unit_pos.ne']
    ring
  rw [e]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos p.coin_pos]
  apply (add_le_add ((valuation s).abs (b:=p.e.s^400) (by rises) (by rises) (by rises))
    (mul_le_mul_of_nonneg_left (s.lead_fog hf) p.coin_pos.le)).trans
  rises [(valuation s).symm.coarse (by rises)]

end OAI.NumberTheory.EllipticRank.Geo

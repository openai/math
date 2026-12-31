module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeResult
public import OAI.NumberTheory.Langlands.AG.ChowBuild.ChargeScale
public import OAI.NumberTheory.Langlands.AG.ChargeScale
public import OAI.NumberTheory.Langlands.AG.SupCharge
public import OAI.NumberTheory.Langlands.AG.SupParts

/-!
# Adams scaling of the extended charge
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild
open Space SupOp

variable {k : Type} [Field k] [ChowField k]
variable [ChowBM k] [BMLibrary k] [Biv (Space k)] [ChowCharge k] [ChargeAPI k]
variable [HomogeneousSeeds (Space k)]
variable {X Y : Space k} {i : Y ⟶ X} {s : Set X.Pt}
local notation "p" => ringChar k

variable [MatchCharge k] [QOps k] [Refinement k] [GChargeScale k]

omit [ChargeAPI k] in
lemma Holds.scale [QP X] [QP Y] (hi : Holds i s) (x : WK s) (d : ℤ) :
    (charge i s (WK.frobPull p x)).part d = G.weight k d • (charge i s x).part d := by
  rw [MatchCharge.charge_eq hi,MatchCharge.charge_eq hi]
  apply Op.ext
  intro _ _ _ _ _ _ sq z
  rw [Op.smul_act, Op.act, Op.act, Op.part_raw _ hi.carries.rep, Op.part_raw _ hi.carries.rep,
    part_scale hi (hi.qCharge_extends x) (hi.qCharge_extends _) d]
  rfl

variable [RedAPI k]

lemma qp_scale [QP X] (hs : IsClosed s) (x : WK s) (d : ℤ) :
    (ch s (WK.frobPull p x)).part d = G.weight k d • (ch s x).part d := by
  have := RedAPI.qp hs
  have hi := Holds.red hs
  rw [← hi.carries.send_charge,← hi.carries.send_part,hi.scale,map_smul,hi.carries.send_part,
    hi.carries.send_charge]

variable [WK.ContinuityAPI k]

lemma Tower.scale (r : Tower X) (hs : IsClosed s) (x : WK s) (d : ℤ) :
    (ch s (WK.frobPull p x)).part d = G.weight k d • (ch s x).part d := by
  obtain ⟨i,t,ht,e,y,rfl⟩ := r.wk_lift hs x
  rw [← WK.pull_frobPull, ← pull_ch ht _ e, ← pull_part ht,
    qp_scale ht,map_smul,pull_part ht,pull_ch ht]

variable [TowerAPI k]

lemma scale (hs : IsClosed s) (x : WK s) (d : ℤ) :
    (ch s (WK.frobPull p x)).part d = G.weight k d • (ch s x).part d := by
  apply ext_basis hs approx_basis
  rintro T f ⟨r⟩
  rw [map_smul,pull_part hs,pull_part hs,pull_ch hs,pull_ch hs,WK.pull_frobPull]
  exact r.scale (hs.preimage (continuous_ptMap f)) _ d

theorem chargeScale : ChargeScale k where
  part q _ _ _ _ _ _ _ hi x d := by
    obtain rfl := chow_char k q
    apply hi.bijective_send.injective
    rw [map_smul,hi.send_part,hi.send_part,hi.send_charge,hi.send_charge]
    exact scale hi.closed x d

end ChowBuild
end OAI.NumberTheory.Langlands.AG

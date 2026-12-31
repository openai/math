module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.SecondRoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondStationGood

-- internal

/-!
# The rate κ, roughness s, and their place in the parameter hierarchy

Isolate the dependencies of one choice: an interval of rates realized
by stable stations. Existence is a theorem (`Stocked` module) not a
dependency of the definition. We use the interval to define κ, with a
fallback that ensures positivity and the window unconditionally.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

noncomputable section

namespace Stock

-- begin internal

private def Stocked (c : Source.Config) (w : ℝ × ℝ) : Prop :=
  w.1 < w.2 ∧ ∀ k ∈ Set.Icc w.1 w.2,
    ∃ s : Station c, s.Good ∧ s.Stable ∧ s.v.κ = k

-- end internal

/-- The (closed) interval of stocked rates, chosen before the challenge. -/
public def interval (p : Epoch.Past Ep.challenge_stage) : ℝ × ℝ := /-impl-/
  Classical.epsilon (Stocked (@Ep.cfg (Epoch.extend _ p)))

end Stock

namespace Ep
open Epoch

section
variable [Epoch]

@[expose] public def lo : ℝ := (Stock.interval (past challenge_stage)).1
@[expose] public def hi : ℝ := (Stock.interval (past challenge_stage)).2

private def requested : ℝ :=
  if lo < challenge ∧ challenge < hi then challenge else (lo + hi) / 2

/-- Chosen rate, answering the challenge for generic epochs if in the open interval. -/
public def κ : ℝ :=
  if 0 < requested ∧ |1 / 2 + 1 / requested - (root + 1 / 2)| < 1 / 10 then requested
  else (root : ℝ)⁻¹

@[expose] public def s : ℝ := 1 / 2 + 1 / κ

public theorem κ_pos : 0 < κ := by
  unfold κ
  split
  · next h => exact h.1
  · exact inv_pos.mpr (Nat.cast_pos.mpr root_pos)

public theorem s_close : |s - (root + 1 / 2)| < 1 / 10 := by
  unfold s κ
  split
  · next h => exact h.2
  · rw [one_div ((root : ℝ)⁻¹), inv_inv]
    rw [add_comm, sub_self, abs_zero]
    exact div_pos one_pos (by norm_num)

end

public theorem early_lo : Early challenge_stage lo :=
  (Early.before _ Stock.interval).map Prod.fst

public theorem early_hi : Early challenge_stage hi :=
  (Early.before _ Stock.interval).map Prod.snd

set_option backward.isDefEq.respectTransparency.types false in
public theorem early_κ : Early 40000001 κ := by
  intro p q hpq
  have hl := (early_lo.mono (by decide : _ ≤ 40000001)) p q hpq
  have hh := (early_hi.mono (by decide : _ ≤ 40000001)) p q hpq
  have hr := (early_root.mono (by decide : _ ≤ 40000001)) p q hpq
  simp only [κ, requested, challenge, hl, hh, hr, hpq challenge_stage (by decide)]

public theorem early_s : Early 40000001 s :=
  early_κ.map (fun k => 1 / 2 + 1 / k)

end Ep

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module

public import OAI.NumberTheory.Beal.Sensor.Combine
public import OAI.NumberTheory.Beal.Sensor.PageCost
public import OAI.NumberTheory.Beal.Sensor.NoiseCost

/-! Bracket inequality from recovery and accounting. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

open Cone Sensor ProbeCalculus Profile OAI.NumberTheory.Transcendence.Arith Asymptotic Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : Type} {A : Env X}
  {J D : Type} {N : ℕ} {P : Mux K A J D N}
  {v : FinPlace K} {κ : ℝ} {L : ScaledModel v κ}
  {S : Schedule P v κ} {T : ℝ}
  (R : S.Run T L)

variable [Fintype J] [Fintype D] [Finite X] [Nonempty X]

omit [Finite X] [Nonempty X] in
theorem outer_backing [Costs] :
    outer L.u (LocalModel.U L.B) R.backing = R.pageBill + R.noiseBase.cost + R.excess := by
  rw [backing, outer_mk, mk_add, mk_add,
    pageBill, noiseBase, Read.pi_cost, excess]
  rw [mk_const, map_sum, mk_sum, mk_sum]
  simp only [Read.raise_bot (R.level_nonneg _),
    Read.cost_tap_drift (R.level_nonneg _), mk_sum]
  rfl

variable [Profiles]

/-- Cost of padding with complementary profiles. -/
theorem padding :
    R.padded.cost ≤ (R.transcript R.full).cost + R.space R.extraMode := by
  have hb : R.noiseBase.right R.pageEnv ≤ R.transcript R.full :=
    (le_trans (b := R.base) le_sup_right le_sup_left)
  exact ((((R.noises_ub R.radial_extra).comap (.of_forall fun _ => Env.local_snd)).sup_left
    (R.transcript R.full)).mono le_rfl (sup_le le_rfl hb)).cost

variable [Bose]

/-- The part above the noise cap costs at most the residual capacities. -/
theorem residual_ub :
    (R.transcript R.full).UB (R.transcript R.cap) R.excess := by
  refine Read.UB.sup_left (Read.ub_finset_sup fun i _ => Read.ub_finset_sup fun a _ => ?_) _
  exact (Probe.read_ub (R.mix_typed i) _ _).weaken
    (toll_resid L (focus P i a) (R.ok.curve i a)).le

theorem cost_upper :
    (R.transcript R.full).cost ≤ (R.pages false).cost + R.noiseBase.cost + R.excess := by
  rw [← Read.prod_cost]
  exact R.residual_ub.cost.trans (add_le_add (Read.cost_mono R.cap_upper) le_rfl)

theorem cost_lower :
    (R.pages true).cost + R.noiseBase.cost + R.excess ≤ (R.transcript R.full).cost := by
  have h := R.padded_lower.trans R.padding
  rw [noise_full, ← add_assoc] at h
  rw [← space_sub, ← add_sub_assoc, sub_le_iff_le_add]
  exact h

omit [Profiles] [Bose] in
private theorem subBacking {G : Type} [AddCommGroup G] (p b e a z : G) :
    p + b + e - (a + b + e) - z = p - a - z := by abel

theorem bracket_of_cost [Costs]
    (h : (R.transcript R.full).cost = outer L.u (LocalModel.U L.B) R.raw) : R.Bracket := by
  constructor
  · rw [← outer_le (v := LocalModel.U L.B), map_neg, map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans ?_ (sub_le_sub (sub_le_sub R.cost_lower le_rfl) le_rfl)
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost true)).1
  · rw [← outer_le (v := LocalModel.U L.B), map_sub, map_sub,
      outer_const, outer_const, ← h, R.outer_backing]
    refine le_trans (sub_le_sub (sub_le_sub R.cost_upper le_rfl) le_rfl) ?_
    rw [subBacking]
    exact (abs_le.mp (R.pages_cost false)).2

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

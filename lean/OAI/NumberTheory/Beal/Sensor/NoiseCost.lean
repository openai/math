module

public import OAI.NumberTheory.Beal.Sensor.Phase
public import OAI.NumberTheory.Beal.Sensor.Toll
public import OAI.NumberTheory.Beal.Sensor.Raise
import OAI.NumberTheory.Beal.Sensor.Seed

/-! Accounting for noise and residual costs. -/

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

variable [Fintype D]

/-- Noise capacities (relative to seed floors). -/
def space (f : P.Noise → ℝ → ℝ) :=
  ∑ u : P.Noise, toll L u.2.2.val (R.ear u (f u))

/-- Residual space, total. -/
def excess (_R : S.Run T L) :=
  ∑ i, ∑ a : P.Piece i, toll L a.val (S.curve T i a).resid

/-- Net noise capacity: full less extra. -/
theorem space_sub [Bose] : R.space R.winMode - R.space R.extraMode = R.excess := by
  rw [space, space, ← Finset.sum_sub_distrib]
  unfold Noise
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    toll_savings (c := S.curve T i a) L a.val (R.ok.curve i a)

variable [Profiles]

theorem noises_ub {f : P.Noise → ℝ → ℝ} (hf : ∀ u, Radial 0 (f u)) :
    (R.noises f).UB R.noiseBase (R.space f) := by
  refine Read.ub_finset_sup fun u _ => ?_
  refine Read.UB.comap (.of_forall fun _ _ _ _ h => h u) ?_
  let p : Probe L.series u.2.2.val L.R := .tap 0
  have h := Probe.ub_raise_read (L.win u.2.2.val .id 0 (R.ear u (f u))) p
    (R.noise_typed u) (R.level_nonneg u)
  have hr := R.radial_ear u (hf u)
  unfold p at h
  rw [Probe.read_tap (R.noise_typed u), Read.tap_zero,
    Probe.defect_tap_right (L.tap_le_win_zero hr), Probe.cap_zero, len_win _ _ hr] at h
  exact h

variable [Bose]

omit [Fintype D] in
private theorem fill (u : P.Noise) :
    toll L u.2.2.val (R.ear u (R.winMode u)) ≤
      (R.noiseRead u (R.winMode u)).cost := by
  have hr := R.radial_ear u (R.radial_win u)
  rw [← len_win _ _ hr, noiseRead]
  rcases u with ⟨i,j,a⟩
  let c := S.curve T i a
  have hc : c.Valid := R.ok.curve i a
  have hpos := add_pos_of_pos_of_nonneg hc.Q (hc.slope j)
  rw [L.win_congr hr (Radial.hinge 0 (c.H - c.level j) hpos) (fun _ h => hc.listen_full h j)]
  exact L.win_seed R.scale _ R.σ _ hpos

/-- The seed noise fills all of the space heard on it through the full profile. -/
theorem noise_full :
    (R.noises R.winMode).cost = R.noiseBase.cost + R.space R.winMode := by
  refine le_antisymm (R.noises_ub R.radial_win).cost ?_
  rw [noises, noiseBase, Read.pi_cost, Read.pi_cost, space, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Read.cost_raise _ (R.level_nonneg u), Read.cost_bot, zero_add,
    Read.cost_raise _ (R.level_nonneg u), add_comm]
  exact add_le_add (R.fill u) le_rfl

end OAI.NumberTheory.Beal.WindowPrice.Mux.Schedule.Run

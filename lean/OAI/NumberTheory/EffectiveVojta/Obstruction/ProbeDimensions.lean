module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorProbes
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Probe dimensions

We need the logarithmic aspect ratio under control relative to the channel count,
and the dimensions polynomial (of arbitrary fixed growth rate) as functions of `T`.
-/

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (log)
open Filter OAI.NumberTheory.Transcendence.PolyAction

variable (g : JetAgreement)

private lemma aspect_degree (T : ℕ) (hT : 0 < T) (a : Bool) :
    g.plan.L T (g.depth T) a + 1 ≤ ⌈g.R⌉₊ * (g.shallow T + 1) := by
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  have hl : g.K ^ 2 * T + 1 ≤ g.R * (g.scale.rho * T) := by
    scl unfold [OAI.NumberTheory.ABC.Scale.rho] only [ht, g.scale_S, g.hC, g.CK_order, g.R_big]
  exact ((add_le_add (g.L_bound T hT a) le_rfl).trans hl).trans
    (mul_le_mul (Nat.le_ceil _) (Nat.lt_floor_add_one _).le
      (mul_nonneg g.rho_pos.le (by positivity)) (by positivity))

public lemma row_nonempty (T : ℕ) : Nonempty (g.Row T) :=
  ⟨⟨false, Classical.ofNonempty⟩⟩

/-- Polynomial dimension growth and suitable aspect. -/
public theorem dimensions :
    ∃ growth : ℕ, ∀ᶠ T : ℕ in atTop,
      Fintype.card (g.Row T) ≤ T ^ growth ∧
      Fintype.card (g.Col T) ≤ T ^ growth ∧
      log (Fintype.card (g.Row T)) ≤ g.scale.n + log (Fintype.card (g.Col T)) := by
  let B := Fintype.card Bool * ⌈g.R⌉₊ ^ Fintype.card g.σ
  have hr : 0 < ⌈g.R⌉₊ := by scl only [g.R_large]
  have hb : 0 < B := by unfold B; positivity
  have hlog : log B ≤ g.scale.n := by
    unfold B
    rw [Fintype.card_bool, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    scl only [g.card_le, g.R_large, g.n_big]
  refine ⟨Fintype.card g.σ + 1, ?_⟩
  filter_upwards [eventually_ge_atTop B] with T hT
  have ht := hb.trans_le hT
  have ratio : Fintype.card (g.Row T) ≤ B * Fintype.card (g.Col T) := by
    unfold B
    rw [Fintype.card_sigma, mul_assoc, ← smul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ =>
      OAI.NumberTheory.ABC.Rational.Probes.compare_card g.σ hr (g.aspect_degree T ht a)
  have col : Fintype.card (g.Col T) ≤ T ^ Fintype.card g.σ := by
    have := g.three_depth_le T
    have := g.shallow_le T
    exact (Mon.card_le ..).trans (Nat.pow_le_pow_left (by omega) _)
  rw [pow_succ']
  refine ⟨ratio.trans (Nat.mul_le_mul hT col), col.trans (Nat.le_mul_of_pos_left _ ht), ?_⟩
  have := g.row_nonempty T
  refine (Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr ratio)).trans ?_
  rw [Nat.cast_mul, Real.log_mul (by positivity) ((Nat.cast_pos.mpr Fintype.card_pos).ne')]
  exact add_le_add hlog le_rfl

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

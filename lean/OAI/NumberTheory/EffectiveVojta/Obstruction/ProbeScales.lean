module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement
public import OAI.NumberTheory.ABC.Scale
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Parameter choices

From glued data at height `H` with digit width `H/K`, we set up the scale of the
obstruction at a slightly larger height `height = 4 C H`.

We interpose `R = exp exp K` (controls dimension and log norms), and use a very large
power of two `Q` and channel count `n = Q²`. The resulting hierarchy is roughly

`C ≪ K ≪ R ≪ n ≤ size ≪ H`.

In particular there is room for all the simulation primes, with log sizes on a very
small but controlled scale relative to `height`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

open Real (exp)

variable (g : JetAgreement)

def R : ℝ := exp (exp g.K)

def Q : ℕ := 2 ^ ⌈g.R⌉₊

lemma Q_pos : 0 < g.Q := by unfold Q; positivity

def scale : OAI.NumberTheory.ABC.Scale where
  S := g.C ^ 4
  hS := by scl only [g.hC]
  n := g.Q ^ 2
  hn := Nat.one_le_pow _ _ g.Q_pos

def size : ℝ := g.scale.n * g.scale.B

def height : ℝ := 4 * g.C * g.H

lemma scale_S : g.scale.S = g.C ^ 4 := rfl

lemma scale_n : g.scale.n = g.Q ^ 2 := rfl

private lemma tower_mono : Monotone fun n ↦ exp^[n] :=
  Function.monotone_iterate_of_id_le fun x ↦ le_trans (le_add_of_nonneg_right zero_le_one)
    (Real.add_one_le_exp x)

lemma K_lo : exp (exp (exp g.scale.S)) ≤ g.K := by
  refine le_trans ?_ ((tower_mono (show 4 ≤ 20 by norm_num) _).trans g.hK)
  have : g.scale.S ≤ exp g.C := by rw [g.scale_S]; scl only [g.hC]
  exact Real.exp_monotone (Real.exp_monotone (Real.exp_monotone this))

lemma K_big : g.C ^ 100 ≤ g.K := by
  refine le_trans ?_ ((tower_mono (show 1 ≤ 20 by norm_num) _).trans g.hK)
  change _ ≤ exp g.C
  scl only [g.hC]

lemma K_large : 10 ^ 10 ≤ g.K := by scl only [g.hC, g.K_big]

lemma R_big : g.K ^ 100 ≤ g.R := by scl unfold [R] only [g.K_large]

lemma R_large : 10 ^ 10 ≤ g.R := by scl only [g.K_large, g.R_big]

lemma Q_big : g.R ^ 100 ≤ g.Q := by scl unfold [Q] only [g.R_large]

lemma n_big : g.R ^ 100 ≤ g.scale.n := by
  rw [g.scale_n]
  exact g.Q_big.trans (Nat.cast_le.mpr (Nat.le_self_pow (by decide) _))

lemma n_lo : exp g.K ≤ g.scale.n :=
  (show exp g.K ≤ g.R ^ 100 by scl unfold [R] only [g.K_large]).trans g.n_big

lemma n_le : (g.scale.n : ℝ) ≤ g.size := by
  unfold size
  apply le_mul_of_one_le_right (by positivity)
  exact one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 10 ^ 10).trans g.scale.hS)

lemma size_big : g.R ^ 100 ≤ g.size := g.n_big.trans g.n_le

lemma size_large : 10 ^ 10 ≤ g.size := by scl only [g.size_big, g.R_large]

private lemma size_le : 10 ^ 5 * g.size ≤ exp (exp g.R) := by
  unfold size OAI.NumberTheory.ABC.Scale.B
  rw [g.scale_S, g.scale_n]
  have hCR : g.C ≤ g.R := by scl only [g.hC, g.K_big, g.R_big]
  scl unfold [Q] only [g.hC, hCR]

lemma tower_big : exp (exp (10 ^ 5 * g.size)) ≤ exp^[30] g.K :=
  (Real.exp_monotone (Real.exp_monotone g.size_le)).trans
    (tower_mono (show 6 ≤ 30 by norm_num) _)

lemma H_big : exp (10 ^ 5 * g.size) ≤ g.H :=
  (tower_mono (show 1 ≤ 2 by decide) _).trans (g.tower_big.trans g.hH)

lemma H_large : 10 ^ 10 ≤ g.H := by scl only [g.H_big, g.size_large]

lemma H_le : g.H ≤ g.height := by scl unfold [height] only [g.hC, g.H_large]

lemma height_big : exp (10 ^ 5 * g.size) ≤ g.height := g.H_big.trans g.H_le

lemma H_lo : exp (exp g.scale.n) ≤ g.height := by
  refine le_trans ?_ ((g.tower_big.trans g.hH).trans g.H_le)
  exact Real.exp_monotone (Real.exp_monotone
    (g.n_le.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℝ) ≤ 10 ^ 10).trans g.size_large)
      (by norm_num))))

lemma C_pos : 0 < g.C := lt_of_lt_of_le (by norm_num) g.hC

lemma K_pos : 0 < g.K := lt_of_lt_of_le (by norm_num) g.K_large

lemma H_pos : 0 < g.H := lt_of_lt_of_le (by norm_num) g.H_large

lemma height_pos : 0 < g.height := g.H_pos.trans_le g.H_le

lemma CK_order : g.C ≤ g.K := by scl only [g.hC, g.K_big]

lemma KR_order : g.K ≤ g.R := by scl only [g.K_large, g.R_big]

lemma R_size : g.R ≤ g.size := by scl only [g.R_large, g.size_big]

lemma K_size : g.K ≤ g.size := g.KR_order.trans g.R_size

lemma K_H : g.K ≤ g.H := by scl only [g.K_size, g.size_large, g.H_big]

lemma card_le : (Fintype.card g.σ : ℝ) ≤ g.R := g.card

end OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement

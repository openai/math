module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Params

/-!
# Amplification on the entropy scale
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

abbrev flash (n : ℕ) : ℕ := q n ^ 4

abbrev Flash : HZ := uf.cls fun n => (flash n : ℤ)

lemma flash_pos (n : ℕ) : 0 < flash n :=
  pow_pos (zero_lt_one.trans (q_gt_one n)) _

lemma flash_eq : Flash = Q ^ 4 := by
  unfold Q Flash
  ultra with n
  exact Nat.cast_pow ..

lemma den_flash : Den Flash := by
  rw [flash_eq, pow_succ, pow_succ, pow_succ, pow_one]
  exact ((den_Q.mul den_Q).mul den_Q).mul den_Q

lemma grows_q {p : HR} (hp : QP p) : p ≤ Q.intReal := by
  growth +allPairs unfold [q] [hp, huge_N]

lemma grows_flash {p : HR} (hp : QP p) : p ≤ Flash.intReal := by
  growth +allPairs unfold [q] [hp, huge_N]

lemma room_flash {C : ℝ} {k : ℕ} :
    ∀ᶠ n in uf.f, C * (1 + Real.log (mg n)) ^ k ≤ flash n := by
  growth [grows_flash ((qp_std C).mul (QP.pow (QP.add qp_one qp_logM) k))]

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Scalar
import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.CongMat

/-!
# Matrix and denominator identities for local lattices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace ENV

open Local BKF

variable {p : ℕ} [Fact p.Prime] {I J : Type}

theorem eq_light_matrix {A B : Matrix I J (Light p)}
    (h : ∀ r : Ray p, A.map (Steps.eval r) = B.map (Steps.eval r)) : A = B :=
  Matrix.ext fun _ _ ↦ Steps.ext fun r ↦ congrFun (congrFun (h r) _) _

namespace Shader

open ArithmeticGeometry.Langlands

variable [Fintype I] [DecidableEq I] (S : Shader p I)

theorem map_P (a) (r : Ray p) :
    (S.P a).map (Steps.eval r) = S.pm (ix p a r) := rfl

theorem map_U (a) (r : Ray p) :
    (S.U a).map (Steps.eval r) = S.um (ix p a r) := rfl

theorem B_leg (a) : S.B a = leg p 0 a ^ S.w := by
  apply Steps.ext; intro r
  rw [Steps.pow_apply, leg_apply, ix_zero, jump_bot]
  rfl

theorem Q_leg (a) : S.Q a = leg p 0 a ^ S.n := by
  apply Steps.ext; intro r
  rw [Steps.pow_apply, leg_apply, ix_zero, jump_bot]
  rfl

theorem depth_red_Q (a) (r : Ray p) :
    Depth p (Light.red (S.Q a) r) (S.n * (hz p (ix p a r) / (p - 1))) := by
  change Depth p (residue p (δ _ _ ^ S.n)) _
  rw [map_pow]
  exact (depth_δ p _).pow _

theorem red_Q_ne_zero (a) (r : Ray p) : Light.red (S.Q a) r ≠ 0 :=
  (S.depth_red_Q a r).ne_zero

theorem depth_red_B (a) (r : Ray p) :
    Depth p (Light.red (S.B a) r) (S.w * (hz p (ix p a r) / (p - 1))) := by
  change Depth p (residue p (δ _ _ ^ S.w)) _
  rw [map_pow]
  exact (depth_δ p _).pow _

theorem red_B_ne_zero (a) (r : Ray p) : Light.red (S.B a) r ≠ 0 :=
  (S.depth_red_B a r).ne_zero

theorem Q_zero : S.Q 0 = 1 := by
  apply Steps.ext; intro r; simp [Q_apply, qm]

theorem radius_nonneg (a c) : 0 ≤ S.radius a c :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem radius_zero : S.radius 0 0 = 0 := by simp [radius]

variable {S}

namespace Good
variable (s : S.Good)
include s

theorem pm_mul_um (i) : S.pm i * S.um i = S.bm i • 1 := by
  simpa only [jump_bot] using s.up_dn (j := i) bot_le

theorem um_mul_pm (i) : S.um i * S.pm i = S.bm i • 1 := by
  simpa only [jump_bot] using s.dn_up (j := i) bot_le

theorem P_mul_U (a) : S.P a * S.U a = S.B a • 1 := by
  refine eq_light_matrix fun r ↦ ?_
  rw [Matrix.map_mul, map_P, map_U, mmap_smul, mmap_one]
  exact s.pm_mul_um _

theorem U_mul_P (a) : S.U a * S.P a = S.B a • 1 := by
  refine eq_light_matrix fun r ↦ ?_
  rw [Matrix.map_mul, map_U, map_P, mmap_smul, mmap_one]
  exact s.um_mul_pm _

theorem P_zero : S.P 0 = 1 := by
  refine eq_light_matrix fun _ ↦ ?_
  rw [map_P, ix_zero, mmap_one]
  exact s.up_self _

end Good

variable (S)

/-- Positive transfer factor. -/
def posStep (a a' : ℝ) : Matrix I I (Light p) :=
  .of fun i j ↦ Steps.map₂ (ix p a) (ix p a') (fun x y ↦ S.up x y i j)

theorem map_posStep (a a') (r : Ray p) :
    (S.posStep a a').map (Steps.eval r) = S.up (ix p a r) (ix p a' r) := rfl

/-- Decoded cutoff transfer. -/
def rise (a c a' c' : ℝ) : Matrix I I (Light p) :=
  leg p c' c ^ S.n • S.posStep a a'

theorem map_rise (a c a' c') (r : Ray p) :
    (S.rise a c a' c').map (Steps.eval r) =
      jump p (ix p c' r) (ix p c r) ^ S.n • S.up (ix p a r) (ix p a' r) := by
  rw [rise, mmap_smul, map_posStep, map_pow]
  rfl

theorem Q_leg_step {c c'} (h : S.n ≠ 0 → c' ≤ c) :
    S.Q c' * leg p c' c ^ S.n = S.Q c := by
  apply Steps.ext; intro r
  rw [Steps.mul_apply, Q_apply, Q_apply, Steps.pow_apply, leg_apply]
  by_cases hn : S.n = 0
  · simp [qm, hn]
  unfold qm
  rw [← mul_pow, δ_mul_jump p (ix_mono r (h hn))]

variable {S}

theorem Good.posStep_mul_P (s : S.Good) {a a'} (h : ¬S.idle → a ≤ a') :
    S.posStep a a' * S.P a = S.P a' := by
  refine eq_light_matrix fun r ↦ ?_
  rw [Matrix.map_mul, map_posStep, map_P, map_P]
  unfold pm
  by_cases hi : S.idle
  · simp [s.up_idle hi]
  · exact s.up_comp bot_le (ix_mono r (h hi))

theorem Good.rise_mul_P (s : S.Good) {a c a' c'} (h : S.Step a c a' c') :
    S.Q c' • (S.rise a c a' c' * S.P a) = S.Q c • S.P a' := by
  rw [rise, smul_mul_assoc, s.posStep_mul_P h.1, smul_smul, S.Q_leg_step h.2]

variable (S)

/-- Uniform estimate on depth per unit radius. -/
def limit : ℝ := max (S.w : ℝ) (S.n : ℝ) * (p : ℝ) ^ 2 / (p - 1)

theorem limit_nonneg : 0 ≤ S.limit := by
  unfold limit
  have : 0 < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  positivity

private theorem bound (a c v : ℝ) (k : ℕ)
    (hk : (k : ℝ) ≤ max (S.w : ℝ) (S.n : ℝ))
    (hv : k ≠ 0 → v ≤ S.radius a c) (r : Ray p) :
    k * (hz p (ix p v r) / (p - 1)) ≤ S.limit * S.radius a c := by
  by_cases h : k = 0
  · rw [h, Nat.cast_zero, zero_mul]
    exact mul_nonneg S.limit_nonneg (S.radius_nonneg a c)
  unfold limit
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _
    (sub_nonneg.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hk
    (mul_nonneg (sq_nonneg _) (S.radius_nonneg a c)))
  exact mul_le_mul_of_nonneg_left ((ix_hz r v).trans <| mul_le_mul_of_nonneg_left
    (max_le (hv h) (S.radius_nonneg a c)) (sq_nonneg _)) (Nat.cast_nonneg _)

theorem depth_bound_Q (a c) (r : Ray p) :
    ∃ d ≤ S.limit * S.radius a c, Depth p (Light.red (S.Q c) r) d :=
  ⟨_, S.bound _ _ c S.n (le_max_right ..)
    (fun h ↦ by simp [radius, h]) r, S.depth_red_Q c r⟩

variable {S}

theorem Good.depth_bound_B (s : S.Good) (a c) (r : Ray p) :
    ∃ d ≤ S.limit * S.radius a c, Depth p (Light.red (S.B a) r) d := by
  refine ⟨_, S.bound _ _ a S.w (le_max_left ..) ?_ r, S.depth_red_B a r⟩
  intro h
  have : ¬S.idle := mt s.w_idle h
  simp [radius, this]

theorem rise_ofKit_tate {K : Kit p I} (t : K.Tate) {a a' : ℝ} (h : a ≤ a') (c c' : ℝ) :
    (ofKit K).rise a c a' c' = leg p a a' • 1 := by
  refine eq_light_matrix fun r ↦ ?_
  rw [map_rise, mmap_smul, mmap_one]
  dsimp [ofKit]
  rw [t.up (ix_mono r h), t.n, pow_zero, one_smul]
  rfl

theorem rise_plus (k : ℕ) (a c a' c' : ℝ) :
    (plus p k).rise a c a' c' = leg p a a' ^ k • 1 := by
  refine eq_light_matrix fun r ↦ ?_
  rw [map_rise, mmap_smul, mmap_one, map_pow]
  dsimp [plus]
  rw [pow_zero, one_smul]
  rfl

theorem rise_minus (k : ℕ) (a c a' c' : ℝ) :
    (minus p k).rise a c a' c' = leg p c' c ^ k • 1 := by
  refine eq_light_matrix fun r ↦ ?_
  rw [map_rise, mmap_smul, mmap_one, map_pow]
  rfl

end Shader
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP

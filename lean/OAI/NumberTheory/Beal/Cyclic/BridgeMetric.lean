module

public import OAI.NumberTheory.Beal.Cyclic.Shape
public import OAI.NumberTheory.Beal.Cyclic.LocalBridge
public import OAI.NumberTheory.Beal.Spectral.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real Spectral
open scoped ComplexConjugate Matrix

variable (s : Shape)

/-- Unscaled discriminant length. -/
def D : ℝ := sqrt (4 - (s.e : ℝ)^2)

lemma D_pos : 0 < s.D := by cases s <;> norm_num [D, e]

lemma D_sq : s.D^2 = 4 - (s.e : ℝ)^2 := sq_sqrt (by cases s <;> norm_num [e])

lemma delta_eq : s.delta = log s.D := rfl

/-- Squared norm of a complex row. -/
def Q (y : Fin 2 → ℂ) : ℝ :=
  ((s.D * ‖y 0‖)^2 + ‖2 * y 1 + s.e * y 0‖^2) / (2 * s.D)

lemma Q_pos {y : Fin 2 → ℂ} (hy : y ≠ 0) : 0 < s.Q y := by
  have := s.D_pos
  unfold Q
  by_cases h : y 0 = 0
  · have h' : y 1 ≠ 0 := by
      intro h1
      apply hy; funext i; rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> assumption
    rw [h, mul_zero, add_zero, norm_mul, Complex.norm_ofNat]
    positivity
  positivity

lemma Q_smul (a : ℂ) (y : Fin 2 → ℂ) :
    s.Q (a • y) = ‖a‖^2 * s.Q y := by
  simp only [Q, Pi.smul_apply, smul_eq_mul]
  rw [show 2 * (a * y 1) + s.e * (a * y 0) = a * (2 * y 1 + s.e * y 0) by ring,
    norm_mul, norm_mul a]
  ring

lemma Q_conj (y : Fin 2 → ℂ) :
    s.Q (fun i ↦ conj (y i)) = s.Q y := by
  have h : 2 * conj (y 1) + s.e * conj (y 0) = conj (2 * y 1 + s.e * y 0) := by simp [map_ofNat]
  rw [Q, Q, h, Complex.norm_conj, Complex.norm_conj]

lemma continuous_Q : Continuous s.Q := by unfold Q; fun_prop

lemma Q_row {w : ℂ} (hw : s.Root w) (z : ℂ) :
    s.Q (s.row w z) = s.D * (1 + ‖z‖^2) := by
  have he : (2 * w + s.e)^2 = -((s.D:ℂ)^2) := by
    rw [← Complex.ofReal_pow, D_sq]
    push_cast
    unfold Root at hw
    linear_combination 4 * hw
  have hn : ‖2 * w + s.e‖^2 = s.D^2 := by
    simpa using congrArg (‖·‖) he
  have hl : 2 * s.row w z 1 + s.e * s.row w z 0 =
      (2 * w + s.e) * (1 + z) := by simp [row]; ring
  rw [Q, hl, norm_mul, mul_pow, mul_pow, hn]
  rw [show s.row w z 0 = 1 - z from rfl]
  apply (div_eq_iff (by have := s.D_pos; positivity)).mpr
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_add, map_one]
  ring

lemma Q_alpha (F : Flag) :
    s.Q (fun i ↦ F.α i) =
      (2 * ((F.α 0:ℝ)^2 + s.e * (F.α 0:ℝ) * F.α 1 + (F.α 1:ℝ)^2)) / s.D := by
  simp only [Q, mul_pow, s.D_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma penalty_eq (F : Flag) :
    s.penalty F = log (s.Q (fun i ↦ F.α i)) / 2 := by
  have hp := s.Q_pos (F.α_ne_zero (R := ℂ))
  rw [Q_alpha, lt_div_iff₀ s.D_pos, zero_mul, mul_pos_iff_of_pos_left zero_lt_two] at hp
  rw [Q_alpha, log_div (mul_ne_zero (by norm_num) hp.ne') s.D_pos.ne',
    log_mul (by norm_num) hp.ne', penalty, delta_eq]
  ring

lemma wedge_le (x y : Fin 2 → ℂ) :
    ‖x 0 * y 1 - x 1 * y 0‖^2 ≤ s.Q x * s.Q y := by
  let a := s.D * ‖x 0‖
  let b := ‖2 * x 1 + s.e * x 0‖
  let c := s.D * ‖y 0‖
  let d := ‖2 * y 1 + s.e * y 0‖
  have h : 2 * ‖x 0 * y 1 - x 1 * y 0‖ ≤ ‖x 0‖ * d + b * ‖y 0‖ := by
    have e : 2 * (x 0 * y 1 - x 1 * y 0) =
        x 0 * (2 * y 1 + s.e * y 0) - (2 * x 1 + s.e * x 0) * y 0 := by ring
    rw [← Complex.norm_ofNat 2, ← norm_mul, e]
    simpa only [norm_mul] using norm_sub_le (x 0 * (2 * y 1 + s.e * y 0))
      ((2 * x 1 + s.e * x 0) * y 0)
  have := s.D_pos
  rw [Q, Q, div_mul_div_comm, ← sq, le_div_iff₀ (by positivity), ← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ a*d + b*c from ?_) _).trans ?_
  · dsimp only [a,c]
    linear_combination s.D * h
  · change _ ≤ (a^2 + b^2) * (c^2 + d^2)
    linear_combination sq_nonneg (a*c - b*d)

/-- The target graph matrix after normalization to determinant one. -/
def target : Matrix (Fin 2) (Fin 2) ℂ :=
  ((s.D : ℂ)⁻¹) • !![2, -(s.e : ℂ); -(s.e : ℂ), 2]

lemma det_target : s.target.det = 1 := by
  have h : (s.D : ℂ) ≠ 0 := by exact_mod_cast s.D_pos.ne'
  rw [target, Matrix.det_smul, Fintype.card_fin, inv_pow,
    inv_mul_eq_one₀ (pow_ne_zero _ h), Matrix.det_fin_two]
  rw [← Complex.ofReal_pow, D_sq]
  simp; ring

private def adjQuad (F : Flag) (M : Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  let a : Fin 2 → ℂ := fun i ↦ F.α i
  (a ᵥ* M.adjugate) ⬝ᵥ a

private lemma adjQuad_target (F : Flag) :
    adjQuad F s.target = s.Q (fun i ↦ F.α i) := by
  dsimp only [adjQuad]
  rw [Q_alpha, Matrix.adjugate_fin_two]
  simp [target, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private lemma adjQuad_smul (F : Flag) (r : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    adjQuad F (r • M) = r * adjQuad F M := by
  dsimp only [adjQuad]
  rw [Matrix.adjugate_smul, Matrix.vecMul_smul, smul_dotProduct]
  simp

private lemma logdet_smul (r : ℝ) (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ‖((r : ℂ) • M).det‖ ≠ 0) :
    log ‖((r : ℂ) • M).det‖ = 2 * log r + log ‖M.det‖ := by
  rw [Matrix.det_smul, Fintype.card_fin, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr] at h ⊢
  rw [log_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), log_pow]
  norm_num

private lemma fee_eq (F : Flag) (r : ℝ) (hr : 0 < r) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hd : ‖((r : ℂ) • M).det‖ ≠ 0)
    (ha : ‖adjQuad F ((r : ℂ) • M)‖ ≠ 0) :
    F.fee M = log ‖adjQuad F ((r : ℂ) • M)‖ / 2 - log ‖((r : ℂ) • M).det‖ / 4 := by
  rw [logdet_smul _ hr M hd]
  rw [Matrix.det_smul, norm_mul] at hd
  rw [adjQuad_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at ha ⊢
  dsimp only [Flag.fee]
  dsimp only [adjQuad] at ha ⊢
  rw [log_mul hr.ne' (right_ne_zero_of_mul ha), Matrix.inv_def, Ring.inverse_eq_inv,
    Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, norm_mul, norm_inv,
    log_mul (inv_ne_zero (right_ne_zero_of_mul hd)) (right_ne_zero_of_mul ha), log_inv]
  ring

open Filter Topology

lemma tendsto_fees {ι : Type*} {l : Filter ι} {M : ι → Matrix (Fin 2) (Fin 2) ℂ} {r : ι → ℝ}
    (hr : ∀ᶠ i in l, 0 < r i)
    (hc : Tendsto (fun i ↦ (r i : ℂ) • M i) l (𝓝 s.target)) :
    Tendsto (fun i ↦ log ‖(M i).det‖ / 2 + log (r i)) l (𝓝 0) ∧
      ∀ F : Flag, Tendsto (fun i ↦ F.fee (M i)) l (𝓝 (s.penalty F)) := by
  let P := fun i ↦ (r i : ℂ) • M i
  have hd : Tendsto (fun i ↦ ‖(P i).det‖) l (𝓝 1) := by
    simpa only [id_eq, norm_one, Function.comp_def, det_target] using
      (continuous_id.matrix_det.continuousAt.tendsto.comp hc).norm
  constructor
  · simpa using ((hd.log one_ne_zero).div_const 2).congr'
      (show (fun i ↦ log ‖(P i).det‖ / 2) =ᶠ[l]
          (fun i ↦ log ‖(M i).det‖ / 2 + log (r i)) by
        filter_upwards [hr, hd.eventually_ne one_ne_zero] with i hp hn
        dsimp only [P]
        rw [logdet_smul _ hp _ hn]; ring)
  · intro F
    rw [s.penalty_eq]
    let b := s.Q (fun i ↦ F.α i)
    have hb : 0 < b := s.Q_pos F.α_ne_zero
    have ha : Tendsto (fun i ↦ ‖adjQuad F (P i)‖) l (𝓝 b) := by
      have hcon : Continuous (adjQuad F) :=
        (continuous_const.matrix_vecMul continuous_id.matrix_adjugate).dotProduct continuous_const
      have h := (hcon.continuousAt.tendsto.comp hc).norm
      rw [adjQuad_target, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h
      exact h
    have h := ((ha.log hb.ne').div_const 2).sub ((hd.log one_ne_zero).div_const 4)
    rw [log_one, zero_div, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hr, hd.eventually_ne one_ne_zero, ha.eventually_ne hb.ne'] with i hp h₁ h₂
    exact (fee_eq _ _ hp _ h₁ h₂).symm

end OAI.NumberTheory.Beal.Cyclic.Shape

module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DifferentialBound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quantitative variation on a slice
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open OAI.NumberTheory.Transcendence PeriodBounds Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec SchwarzBounds Filter _root_.Topology
open scoped Matrix.Norms.Frobenius

variable {n : Type} [DecidableEq n] [Fintype n]

open Metric

section
variable (x : n → ℂ)

@[expose] def quad : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun A => (star x ⬝ᵥ A *ᵥ x).re,by simp [add_mulVec,dotProduct_add]⟩,by simp [smul_mulVec,dotProduct_smul]⟩

omit [DecidableEq n] in
lemma quad_def (H : Mat n) : quad x H = (star x ⬝ᵥ H *ᵥ x).re := rfl

omit [DecidableEq n] in
lemma quad_move (H A : Mat n) :
    quad (A *ᵥ x) H = quad x (star A * H * A) := by
  rw [quad_def,quad_def, adjoint_dot,mulVec_mulVec,mulVec_mulVec]
  rfl

lemma quad_one : quad x 1 = ∑ i, ‖x i‖^2 := by
  simp [quad_def,dotProduct,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]

lemma quad_le (A : Mat n) : |quad x A| ≤ ‖A‖ * quad x 1 := by
  let Y := vecMulVec x (star x)
  have y H : pair Y H = quad x H := by
    rw [pair_def,quad_def]
    rw [trace_mul_comm]
    simp [Y,star_eq_conjTranspose,mul_vecMulVec,dotProduct_comm]
  have sm : ‖Y‖ ^ 2 = quad x 1 ^ 2 := by
    rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
    simp [Y,vecMulVec, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,quad_one]
    ring

  by_cases a : A = 0
  · simp [a]
  rw [← y,pair_symm]
  apply le_of_sq_le_sq _ (by rw [quad_one]; positivity)
  rw [sq_abs,mul_pow,← sm]
  exact pair_sq A Y (sq_pos_of_pos (norm_pos_iff.mpr a)) le_rfl

end

/-- Log Hodge squared length. -/
@[expose] def ell (B : Pairing n) (F : Filtration n) (x : n → ℂ) :=
  Real.log (quad x (B.H F))

variable {B : Pairing n} {F : ℂ → Filtration n} {z : ℂ} {R : ℝ}

lemma ell_zero (B : Pairing n) (F : Filtration n) : ell B F 0 = 0 := by
  simp [ell,quad_def]

open scoped ComplexOrder in
lemma quad_pos {G} (h : B.Positive G) {x : n → ℂ} (hx : x ≠ 0) :
    0 < quad x (B.H G) :=
  (Complex.pos_iff.mp (h.posDef.dotProduct_mulVec_pos hx)).1

lemma stride (rp : 0 < R)
    (h : ∀ w ∈ closedBall z R, Regular B F w)
    (x : n → ℂ) :
    DifferentiableAt ℝ (fun w => ell B (F w) x) z ∧
      ‖fderiv ℝ (fun w => ell B (F w) x) z‖ ≤ 32 * cap B / R := by
  have c1 : 1 ≤ cap B := cap_ge_one
  have k : 0 < 32 * cap B / R := by positivity
  by_cases hx : x = 0
  · simp [hx,ell_zero,k.le]
  have hz := h z (mem_closedBall_self rp.le)
  have q : 0 < quad x (B.H (F z)) := quad_pos hz.self_of_nhds.1 hx
  have dt := ((quad x).hasFDerivAt.comp z
    ((smooth_H hz).differentiableAt (by decide)).hasFDerivAt).log q.ne'
  refine ⟨dt.differentiableAt, ContinuousLinearMap.opNorm_le_bound _ k.le (fun v => ?_)⟩
  erw [dt.fderiv]
  let := Schwarz.of_prerequisites
  obtain ⟨p,g,s⟩ := Schwarz.gauge hz
  obtain ⟨y,hy⟩ := mat_surj (g z).isUnit x
  have t : ‖theta p g z 1‖ ≤ 8*cap B/R := by
    have e := energy_bound rp h
    rw [energy_eq hz s, ← mul_pow] at e
    rw [le_div_iff₀ rp]
    apply le_of_sq_le_sq (e.trans _) (by positivity)
    nlinarith only [c1]
  have a : ‖(-2 : ℂ) • psi p g z v‖ ≤ 32*cap B/R * ‖v‖ := by
    rw [norm_smul,norm_neg,psi,(Schwarz.harmonic hz s).hol v]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (norm_nonneg _)).trans ?_
    rw [norm_star,norm_smul]
    norm_num
    rw [div_eq_mul_inv] at t ⊢
    linarith only [mul_le_mul_of_nonneg_left t (norm_nonneg v)]
  change ‖(quad x (B.H (F z)))⁻¹ * quad x (rates B F z v)‖ ≤ _
  rw [Real.norm_eq_abs,abs_mul,abs_inv,abs_of_pos q,inv_mul_le_iff₀ q,mul_comm (quad x _)]
  have m : quad x (B.H (F z)) = quad y 1 := by
    rw [← hy,quad_move]
    congr 1; exact s.frames.self_of_nhds.metric
  rw [m,← hy,quad_move,read_rates hz s]
  exact (quad_le ..).trans (mul_le_mul_of_nonneg_right a (m ▸ q.le))

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

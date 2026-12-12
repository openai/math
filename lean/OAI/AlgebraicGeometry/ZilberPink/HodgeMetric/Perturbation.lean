module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.NearbyMarking
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.AnalyticCoordinates
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import Mathlib.Analysis.Complex.Schwarz

/-!
# Perturbing BoundaryPair coordinates
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Metric

lemma hol_move {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {x y : X} {r R : ℝ} {f : X → Y}
    (h : DifferentiableOn ℂ f (ball x r))
    (b : ∀ z ∈ ball x r, ‖f z‖ ≤ R)
    (d : ‖y-x‖ < r) : ‖f y - f x‖ ≤ 2*R / r * ‖y-x‖ := by
  have r0 := (norm_nonneg _).trans_lt d
  rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
  refine Complex.dist_le_div_mul_dist_of_mapsTo_ball h ?_
    (by rwa [mem_ball, dist_eq_norm_sub])
  intro z hz
  rw [mem_closedBall, dist_eq_norm_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (b z hz) (b x (mem_ball_self r0)))

section
omit [FiniteDimensional ℚ E]

lemma norm_add_le_mass (B : BoundaryPair E ι) (x) :
    2 + ‖x‖ ≤ mass B x ∧ ‖B.eval x‖⁻¹ ≤ mass B x := by
  unfold mass
  exact ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_left (by positivity)⟩

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

lemma plain_norm_bound (P : Plain E ι) :
    ∃ a : ℕ, ∀ R : ℝ, 2 ≤ R → ∀ x, ‖x‖ ≤ R → ‖P.eval x‖ ≤ R ^ a := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖P.poly‖ (show (1:ℝ) < 2 by norm_num)
  refine ⟨n + P.poly.totalDegree, fun R h x b => ?_⟩
  rw [pow_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (hn.le.trans (pow_le_pow_left₀ (by norm_num) h n))
    (pow_nonneg (by linarith) _))
  exact MvPolynomial.norm_eval₂Hom_le_pow (φ := algebraMap E ℂ) (x := x)
    (fun _ => le_refl _) (by linarith) (fun _ => (norm_le_pi_norm x _).trans b) _

/-- Relative perturbation budget in terms of mass. -/
lemma perturb_mass (B : BoundaryPair E ι) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ x ∈ B.good, ∀ y, ‖y-x‖ ≤ 2*(mass B x ^ a)⁻¹ →
      y ∈ B.good ∧ mass B y ≤ 2*mass B x := by
  obtain ⟨n,hn⟩ := plain_norm_bound B.toPlain
  refine ⟨n+4, by omega, fun x hx y h => ?_⟩
  let M := mass B x
  have m2 : 2 ≤ M := two_le_mass _ _
  have m1 : 1 < M := by linarith
  have m0 : 0 < M := by linarith
  have d : ‖y-x‖ < 1 := by
    apply h.trans_lt
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    exact m2.trans_lt (lt_self_pow₀ m1 (by omega))
  have xm : 2 + ‖x‖ ≤ M := (norm_add_le_mass _ _).1
  have px : 0 < ‖B.eval x‖ := norm_pos_iff.mpr hx
  have mv : ‖B.eval y - B.eval x‖ ≤ ‖B.eval x‖ / 2 := calc
    _ ≤ 2*M^n / 1 * ‖y-x‖ := hol_move (fun z _ =>
      (B.analyticAt_eval (f := fun x => x) (fun i => (ContinuousLinearMap.proj i :
        (Option ι → ℂ) →L[ℂ] ℂ).analyticAt _)
      ).differentiableAt.differentiableWithinAt) (fun z hz =>
        hn _ m2 _ (by rw [mem_ball, dist_eq_norm_sub] at hz; linarith [norm_sub_norm_le z x])) d
    _ ≤ 2*M^n / 1 * (2*(M^(n+4))⁻¹) := by gcongr
    _ = 4/M^3 * M⁻¹ := by rw [pow_add]; field_simp; norm_num
    _ ≤ (1/2)*‖B.eval x‖ := by
      gcongr 1
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [pow_le_pow_left₀ (by norm_num) m2 3]
      · exact (inv_le_comm₀ m0 px).mpr (norm_add_le_mass _ _).2
    _ = _ := by ring
  have dy : ‖B.eval x‖/2 ≤ ‖B.eval y‖ := by
    rw [norm_sub_rev] at mv
    linarith [norm_sub_norm_le (B.eval x) (B.eval y)]
  refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
  have hdy := one_div_le_one_div_of_le (by positivity) dy
  rw [one_div, one_div, inv_div, div_eq_mul_inv] at hdy
  unfold mass
  linarith [norm_sub_norm_le y x, norm_nonneg x]

end

lemma norm_splice {x : ι → ℂ} {z : ℂ} : ‖splice x z‖ = max ‖x‖ ‖z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_) (max_le ?_ ?_)
  · rintro (_|i)
    · exact le_max_right _ _
    · exact (norm_le_pi_norm x i).trans (le_max_left _ _)
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      norm_le_pi_norm (splice x z) (some i)
  · exact norm_le_pi_norm (splice x z) none

lemma norm_splice_zero {x : ι → ℂ} : ‖splice x 0‖ = ‖x‖ := by
  rw [norm_splice, norm_zero, max_eq_left (norm_nonneg x)]

lemma norm_splice_sub {x y : ι → ℂ} {z w : ℂ} :
    ‖splice x z - splice y w‖ = max ‖x-y‖ ‖z-w‖ := by
  rw [← norm_splice]
  congr 1
  funext i; cases i <;> rfl

lemma good_center (B : BoundaryPair E ι) (y : B.D.Mark) :
    splice (center B y) 0 ∈ B.good :=
  (B.good_face _).mp (B.face.good_coord _)

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

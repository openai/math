module

public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.VectorCalculus.DifferentialForms
import OAI.Analysis.Calculus.JetBounds.LieDerivativeBounds
import OAI.Analysis.Calculus.JetBounds.Taylor
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-!
# Cubature for diffusion with stretching

A six-point discretization of a backwards stochastic pullback. Used in Paper IV
with very short time steps and small additive consistency errors; this lets us use
finite walks for the stopped passive estimate of section GV.

The scheme advances a field `q` by sampling backwards from x at
x − h u(x) + noise, then multiplying by an Euler approximation for the
stretch. The consistency proof just expands the samples to second order
and bounds Taylor remainders; it requires estimates on a small neighborhood.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

namespace Cubature
open scoped FastNormed FastVector BigOperators
open Set Metric Finset

abbrev Dir := Fin 3 × Bool

def direction (d : Dir) : R3 :=
  if d.2 then unitVec d.1 else -unitVec d.1

def noise (ν h : ℝ) (d : Dir) : R3 :=
  Real.sqrt (6 * ν * h) • direction d

def back (ν h : ℝ) (u : R3 → R3) (x : R3) (d : Dir) : R3 :=
  x + (-(h • u x) + noise ν h d)

def amp (h : ℝ) (u : R3 → R3) (x : R3) : R3 →L[ℝ] R3 :=
  1 + h • fderiv ℝ u x

def step (ν h : ℝ) (u q : R3 → R3) (x : R3) :=
  amp h u x (𝔼 d, q (back ν h u x d))

def rate (ν : ℝ) (u q : R3 → R3) (x : R3) : R3 :=
  ν • coordLaplacian q x + fderiv ℝ u x (q x) - fderiv ℝ q x (u x)

section
variable {x : R3} {A ν d : ℝ} {u v q r : R3 → R3}

theorem rate_eq (ν) (u q : R3 → R3) : rate ν u q = ν • coordLaplacian q - lieBracket u q := by
  funext x
  rw [rate, Pi.sub_apply, Pi.smul_apply, lieBracket, advect_eq_fderiv, advect_eq_fderiv]
  abel

theorem rate_sub_right (ν : ℝ) (u) (hq : ContDiffAt ℝ 2 q x) (hr : ContDiffAt ℝ 2 r x) :
    rate ν u (q - r) x = rate ν u q x - rate ν u r x := by
  have l : coordLaplacian (q - r) x = coordLaplacian q x - coordLaplacian r x := coordLaplacian_sub hq hr
  rw [rate, rate, rate, l, smul_sub, Pi.sub_apply, map_sub,
    fderiv_sub (hq.differentiableAt (by decide)) (hr.differentiableAt (by decide)), sub_apply]
  abel

/-- Rate difference: use the full operator for change in the
advected field, and the transport/stretching part only for change in
velocity. -/
theorem rate_sub (ν : ℝ) (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (hq : ContDiffAt ℝ 2 q x) (hr : ContDiffAt ℝ 2 r x) :
    rate ν u q x - rate ν v r x = rate ν u (q - r) x + rate 0 (u - v) r x := by
  rw [rate_sub_right ν u hq hr]
  simp only [rate, fderiv_sub hu hv, Pi.sub_apply, map_sub, sub_apply, zero_smul]
  abel

theorem jet_rate {k : ℕ} (ν : ℝ)
    (hu : JetBoundAt (k + 1) 1 1 u x A)
    (hq : JetBoundAt (k + 2) 1 1 q x d) :
    JetBoundAt k 1 1 (rate ν u q) x ((k + 1) * (3 * (k + 2) * |ν| + 6 * A) * d) := by
  rw [rate_eq]
  refine (((hq.coordLaplacian zero_lt_one).const_smul ν).sub
    (hu.lieBracket (hq.order (Nat.le_succ _)) zero_lt_one)).weaken (le_of_eq ?_)
  simp only [lapCost, pdCost_unit, Real.norm_eq_abs]
  push_cast
  ring

theorem norm_rate_le (ν : ℝ) (hu : JetBoundAt 1 1 1 u x A) (hq : JetBoundAt 2 1 1 q x d) :
    ‖rate ν u q x‖ ≤ (6 * |ν| + 6 * A) * d := by
  have h := (jet_rate (k := 0) ν hu hq).norm_le
  norm_num at h
  exact h

theorem rate_lip (ν : ℝ) {B e : ℝ}
    (hu : JetBoundAt 1 1 1 u x A) (hr : JetBoundAt 2 1 1 r x B)
    (hd : JetBoundAt 1 1 1 (u - v) x d) (he : JetBoundAt 2 1 1 (q - r) x e) :
    ‖rate ν u q x - rate ν v r x‖ ≤ (6 * |ν| + 6 * A) * e + 6 * d * B := by
  have hv := hu.sub hd
  have hq := he.add hr
  simp only [Pi.sub_apply, sub_sub_cancel, sub_add_cancel] at hv hq
  rw [rate_sub _ (hu.smooth.differentiableAt (by decide))
    (hv.smooth.differentiableAt (by decide)) hq.smooth hr.smooth]
  simpa only [abs_zero, mul_zero, zero_add] using
    norm_add_le_of_le (norm_rate_le ν hu he) (norm_rate_le 0 hd hr)

/-- Euler passive step defect. -/
def defect (ν d : ℝ) (u q q' : R3 → R3) := q' - q - d • rate ν u q

variable (ν d u) {q' r' : R3 → R3}

theorem defect_short (q q') : defect ν 0 u q q' = q' - q := by simp [defect]

theorem defect_zero : defect ν d u 0 0 = 0 := by
  ext1
  simp [defect, rate]

theorem defect_sub (hq : ContDiffAt ℝ 2 q x) (hr : ContDiffAt ℝ 2 r x) :
    defect ν d u (q - r) (q' - r') x = defect ν d u q q' x - defect ν d u r r' x := by
  simp only [defect, Pi.sub_apply, Pi.smul_apply, rate_sub_right _ _ hq hr, smul_sub]
  abel

theorem defect_add (hq : ContDiffAt ℝ 2 q x) (hr : ContDiffAt ℝ 2 r x) :
    defect ν d u (q + r) (q' + r') x = defect ν d u q q' x + defect ν d u r r' x := by
  have hs : ContDiffAt ℝ 2 (q + r) x := hq.add hr
  rw [← sub_eq_iff_eq_add, ← defect_sub _ _ _ hs hr, add_sub_cancel_right, add_sub_cancel_right]

end

theorem norm_avg_le (f : Dir → R3) : ‖𝔼 d, f d‖ ≤ 𝔼 d, ‖f d‖ :=
  le_expect_of_subadditive norm_zero norm_add_le fun _ _ => by
    simp only [← NNRat.cast_smul_eq_nnqsmul ℝ, norm_smul, smul_eq_mul,
      Real.norm_of_nonneg (NNRat.cast_nonneg _)]

theorem map_avg (M : R3 →L[ℝ] R3) (f : Dir → R3) :
    M (𝔼 d, f d) = 𝔼 d, M (f d) :=
  map_expect (M.restrictScalars _) f _

theorem avg_pairs_le {f : Dir → ℝ} {C : ℝ}
    (h : ∀ i, f (i, true) + f (i, false) ≤ C + C) : 𝔼 d, f d ≤ C := by
  rw [← univ_product_univ, expect_product]
  refine expect_le univ_nonempty fun i _ => ?_
  rw [Fintype.expect_eq_sum_div_card]
  norm_num
  rw [div_le_iff₀ (by norm_num), mul_two]
  exact h i

theorem norm_noise (ν h : ℝ) (d : Dir) :
    ‖noise ν h d‖ = Real.sqrt (6 * ν * h) := by
  simp only [noise, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), direction]
  split <;> simp only [norm_neg, norm_unitVec, mul_one]

theorem noise_true (ν h : ℝ) (i : Fin 3) :
    noise ν h (i, true) = Real.sqrt (6 * ν * h) • unitVec i := rfl

theorem noise_false (ν h : ℝ) (i : Fin 3) :
    noise ν h (i, false) = -noise ν h (i, true) :=
  smul_neg _ _

variable {q : R3 → R3} {x : R3} {ν h : ℝ}

private theorem quadratic (y : R3) :
    taylorApprox 2 q x y =
      q x + fderiv ℝ q x y + (2 : ℝ)⁻¹ • fderiv ℝ (fderiv ℝ q) x y y := by
  rw [taylorApprox_succ, taylorApprox_one, iteratedFDeriv_two_apply]
  norm_num [Nat.factorial]

/-- Exact averaging of the quadratic approximation. -/
private theorem moment (hv : 0 ≤ ν) (hh : 0 ≤ h)
    (hq : ContDiffAt ℝ 2 q x) (y : R3) :
    𝔼 d, taylorApprox 2 q x (y + noise ν h d) =
      taylorApprox 2 q x y + (ν * h) • coordLaplacian q x := by
  apply smul_right_injective _ (show (Fintype.card Dir : ℝ) ≠ 0 by positivity)
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Fintype.card_smul_expect, Fintype.sum_prod_type]
  have pair (i : Fin 3) :
      ∑ b, taylorApprox 2 q x (y + noise ν h (i, b)) =
      (2 : ℝ) • taylorApprox 2 q x y + (6 * ν * h) • partialDeriv i (partialDeriv i q) x := by
    rw [partialDeriv_partialDeriv_eq_fderiv i i hq, Fintype.sum_bool, noise_false]
    simp only [quadratic, map_add, map_neg, add_apply, neg_apply]
    simp only [noise_true, map_smul, smul_apply,
      smul_smul, Real.mul_self_sqrt (show 0 ≤ 6 * ν * h by positivity)]
    module
  simp only [pair, sum_add_distrib, sum_const, ← smul_sum, coordLaplacian]
  norm_num [Dir]
  module

/-- Local consistency with a generous power bound. -/
theorem consistent {u : R3 → R3} {P : ℝ}
    (hP : 10 ≤ P) (hν : ν ∈ Set.Icc 0 P)
    (hh : 0 ≤ h) (small : h * P ^ 5 ≤ 1)
    (hu : JetBoundAt 1 1 1 u x P)
    (hq : JetBoundOn 3 1 1 q (Metric.closedBall x (1 / P)) P) :
    ‖step ν h u q x - (q x + h • rate ν u q x)‖ ≤ P ^ 10 * h * Real.sqrt h := by
  let R := 2 * P * Real.sqrt h
  let y := -(h • u x)
  let s d := y + noise ν h d
  let v := 𝔼 d, q (x + s d)

  have hy : ‖y‖ ≤ R := by pay [hu.norm_le, hP, hh, small]
  have hs (d) : ‖s d‖ ≤ R := by
    pay [hu.norm_le, norm_noise ν h d, hν.1, hν.2, hP, hh, small]
  have hr : R ≤ 1 / P := by pay [hP, hh, small]
  have hx : x ∈ closedBall x (1 / P) := mem_closedBall_self (by pay [hP])

  have remainder {k} {z} (hk : k + 1 ≤ 3) (hz : ‖z‖ ≤ R) :
      ‖q (x + z) - taylorApprox k q x z‖ ≤ P * ‖z‖ ^ (k + 1) := by
    have h : x + z ∈ closedBall x (1 / P) := by simpa [mem_closedBall_iff_norm] using hz.trans hr
    simpa using ((hq.order hk).subset ((convex_closedBall ..).segment_subset hx h)).taylor_le
      zero_lt_one
  have approx {k} (hk : k + 1 ≤ 3) :
      ‖v - 𝔼 d, taylorApprox k q x (s d)‖ ≤ P * R ^ (k + 1) := by
    unfold v
    rw [← expect_sub_distrib]
    refine (norm_avg_le _).trans (expect_le univ_nonempty fun d _ => ?_)
    exact (remainder hk (hs d)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hs d) _) hu.nonneg)

  have decompose : step ν h u q x - (q x + h • rate ν u q x) =
      (v - 𝔼 d, taylorApprox 2 q x (s d)) +
      ((q (x + y) - taylorApprox 1 q x y) - (q (x + y) - taylorApprox 2 q x y)) +
      h • fderiv ℝ u x (v - q x) := by
    change v + h • fderiv ℝ u x v - _ = _
    unfold s rate
    rw [moment hν.1 hh ((hq _ hx).smooth.of_le (by norm_num)), taylorApprox_one]
    unfold y
    rw [smul_sub, smul_add, smul_smul, mul_comm h, map_neg, map_smul, map_sub, smul_sub]
    abel

  have crude : ‖v - q x‖ ≤ P * R := by simpa using approx (k := 0) (by decide)
  rw [decompose]
  pay [approx (k := 2) le_rfl, crude, remainder (k := 1) (by decide) hy,
    remainder (k := 2) le_rfl hy, hu.norm_le, hu.fderiv_le zero_lt_one le_rfl, hP, hh, small]

end Cubature

end

end OAI.Analysis.IncompressibleFlow

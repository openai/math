module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HasLap.Lap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Pulse
public import OAI.NumberTheory.Langlands.PrimeMeasure
public import OAI.NumberTheory.Langlands.ArchMeasure
import OAI.NumberTheory.Langlands.ExplicitDigamma
import OAI.NumberTheory.Langlands.ArchReal

/-!
# The archimedean and rare-prime corrections on a pulse

Before theta smoothing, all the kernels are convolved with the pulse correlation q.
We use a version of the gamma term already anchored at zero frequency (constant = its
Laplace transform at zero). The difference inside is justified by Lipschitz continuity
and gives Laplace integrability up to the imaginary axis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCorr

open Analysis.Langlands

open _root_.MeasureTheory Filter Complex Set
open scoped ComplexConjugate

variable (S : Set Nat.Primes) (r u : ℝ)

def Q (z : ℂ) : ℂ := laplace (fun x => (pulseCorr r u x : ℂ)) z

/-- Gamma piece on q. -/
def gamma (x : ℝ) : ℝ :=
  (digammaℝ (1/2)).re * pulseCorr r u x -
    ∫ y, pulseCorr r u (x-y) - pulseCorr r u x ∂archMeasure (1/2)

def primes (x : ℝ) : ℝ :=
  ∫ y, pulseCorr r u (x-y) ∂primeMeasure S

def primesL (z : ℂ) : ℂ := ∫ y, exp (z*y) ∂primeMeasure S

/-- One-sided correction on q. -/
def corrPlus (x : ℝ) : ℝ := gamma r u x - primes S r u x

/-- Symmetrized correction on q. -/
def corrEven (x : ℝ) : ℝ := corrPlus S r u x + corrPlus S r u (-x)

lemma q_lap (z : ℂ) : HasLap (pulseCorr r u) z (Q r u z) :=
  ⟨HasLap.weighted_iff.mpr (Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (pulseCorr_hasCompactSupport r u).mul_left), rfl⟩

lemma Q_neg (z : ℂ) : Q r u (-z) = Q r u z := by
  have h := (q_lap r u (-z)).reflect
  simp only [pulseCorr_neg] at h
  exact h.unique (q_lap ..)

variable {z : ℂ}

lemma gamma_integrable (x : ℝ) :
    Integrable (fun y => pulseCorr r u (x-y) - pulseCorr r u x) (archMeasure (1/2)) := by
  obtain ⟨C, hC⟩ := pulseCorr_lipschitz r u
  refine ((integrable_arch_id (by norm_num : (0 : ℝ) < 1/2)).norm.const_mul C).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  simpa using hC.norm_sub_le (x-y) x

private lemma gamma_integrable_prod (hz : z.re ≤ 0) :
    Integrable (fun p : ℝ × ℝ => exp (z*p.2) *
      ((pulseCorr r u (p.2-p.1) - pulseCorr r u p.2 : ℝ) : ℂ))
      ((archMeasure (1/2)).prod volume) := by
  obtain ⟨C, hC⟩ := pulseCorr_lipschitz r u
  let A := Real.exp (z.re * -u)
  have hA : 0 ≤ A := (Real.exp_pos _).le
  have hp : (0 : ℝ) < 1/2 := by norm_num
  let P y := A*C*((1+2*u^2)*y + 2*y^3)
  have hP : Integrable P (archMeasure (1/2)) :=
    (((integrable_arch_id hp).const_mul _).add ((integrable_arch_pow hp 2).const_mul _)).const_mul _
  refine (hP.mul_prod integrable_inv_one_add_sq).mono' (by fun_prop) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (archMeasure_ae_pos (1/2))] with ⟨y,x⟩ hy
  change 0 < y at hy
  dsimp only
  rw [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, norm_real,
    ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hd : pulseCorr r u (x-y) = pulseCorr r u x
  · simp only [hd, sub_self, norm_zero, mul_zero, zero_mul]
    unfold P; positivity
  have hx : -u ≤ x ∧ x ≤ u+y := by
    by_cases hx : pulseCorr r u x = 0
    · obtain ⟨_, _⟩ := pulseCorr_support r u (show pulseCorr r u (x-y) ≠ 0 from hx ▸ hd)
      constructor <;> linarith
    · obtain ⟨_, _⟩ := pulseCorr_support r u hx
      constructor <;> linarith
  calc
    _ ≤ A * (C*y) * (1+2*u^2+2*y^2) := by
      gcongr ?_ * ?_ * ?_
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx.1 hz)
      · simpa [abs_of_pos hy] using hC.norm_sub_le (x-y) x
      · have hx2 : x^2 ≤ (u+y)^2 := sq_le_sq' (by linarith [hx.1]) hx.2
        linarith only [hx2, sq_nonneg (u-y)]
    _ = P y := by unfold P; ring

private lemma digamma_sub (hz : z.re ≤ 0) :
    digammaℝ (1/2) - digammaℝ (1/2-z) =
      ∫ y, exp (z*y) - 1 ∂archMeasure (1/2) := by
  have h : 0 < (1/2-z).re := by simp; linarith
  rw [digammaℝ_sub_eq_integral (by norm_num) h, integral_archMeasure]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [real_smul, archDensity]
  push_cast
  rw [div_mul_eq_mul_div, mul_sub, ← exp_add]
  ring_nf

lemma gamma_lap (hz : z.re ≤ 0) :
    HasLap (gamma r u) z (digammaℝ (1/2-z) * Q r u z) := by
  have hq := q_lap r u z
  have h := HasLap.integral (fun y => (hq.shift y).sub hq) (gamma_integrable_prod r u hz)
  simp_rw [← sub_one_mul, integral_mul_const, ← digamma_sub hz] at h
  have h' := (hq.mul (digammaℝ (1/2)).re).sub h
  have e : ((digammaℝ (1/2)).re : ℂ) = digammaℝ (1/2) := by
    simpa using ofReal_re_digammaℝ (1/2)
  rwa [e, ← sub_mul, sub_sub_cancel] at h'

lemma primes_lap (he : Integrable (fun y : ℝ => exp (z*y)) (primeMeasure S)) :
    HasLap (primes S r u) z (primesL S z * Q r u z) :=
  (q_lap r u z).measureConv (pulseCorr_continuous r u) he

lemma primes_far (hz : z.re < -(1/2)) :
    Integrable (fun y : ℝ => exp (z*y)) (primeMeasure S) := by
  rw [← integrable_norm_iff (by fun_prop)]
  simpa [norm_exp] using integrable_prime_exp S (a := -z.re) (by linarith)

variable {S}

lemma primes_sparse (hS : IsSparse S) (hz : z.re ≤ 0) :
    Integrable (fun y : ℝ => exp (z*y)) (primeMeasure S) := by
  have := hS.finite_primeMeasure
  refine Integrable.of_bound (by fun_prop) 1 ?_
  filter_upwards [primeMeasure_ae_pos S] with y hy
  simpa [norm_exp] using mul_nonpos_of_nonpos_of_nonneg hz hy.le

lemma corrPlus_lap (hS : IsSparse S) (hz : z.re ≤ 0) :
    HasLap (corrPlus S r u) z ((digammaℝ (1/2-z) - primesL S z)*Q r u z) := by
  rw [sub_mul]
  exact (gamma_lap r u hz).sub (primes_lap _ _ _ (primes_sparse hS hz))

lemma corrPlus_integrable (hS : IsSparse S) : Integrable (corrPlus S r u) :=
  (corrPlus_lap r u hS (z := 0) (by simp)).integrable

lemma corrEven_lap (hS : IsSparse S) (t : ℝ) :
    HasLap (corrEven S r u) (-(I*t)) ((scalarResidual S t : ℂ) * Q r u (I*t)) := by
  let w := digammaℝ (1/2+I*t) - primesL S (-(I*t))
  have he : scalarResidual S t = 2 * w.re := by
    rw [scalarResidual_eq hS]
    simp [w, primesL, mul_sub]
  have h : HasLap (corrPlus S r u) (-(I*t)) (w*Q r u (I*t)) := by
    simpa only [sub_neg_eq_add, Q_neg] using corrPlus_lap r u hS (z := -(I*t)) (by simp)
  have hQ : conj (Q r u (I*t)) = Q r u (I*t) := by
    have hq := (q_lap r u (I*t)).conjugate
    apply hq.unique
    rw [map_mul, conj_I, conj_ofReal, neg_mul, ← Q_neg]
    exact q_lap ..
  have h' := h.conjugate
  rw [map_neg, map_mul, conj_I, conj_ofReal, neg_mul, map_mul, hQ] at h'
  rw [he, ← add_conj, add_mul]
  exact h.add h'.reflect

lemma corrEven_integrable (hS : IsSparse S) : Integrable (corrEven S r u) :=
  (corrPlus_integrable r u hS).add (corrPlus_integrable r u hS).comp_neg

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ThetaCorr

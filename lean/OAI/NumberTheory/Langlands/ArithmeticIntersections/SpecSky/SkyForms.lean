module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpecSky.SkyArrays
import OAI.NumberTheory.Langlands.Matrix.Frobenius
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Spectral forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open _root_.MeasureTheory Function Filter TimeGroup
open scoped ENNReal NNReal ComplexConjugate

namespace SpecSky

open scoped Analysis.Langlands.Frobenius _root_.Matrix Real Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {E : (TimeGroup G → ℝ) → ℝ≥0∞} {S : Set Nat.Primes} {h : Nat.Primes → Measure G}
variable {s : SpecSky E S h} {a b c : Grid G}

variable {ι : Type*} {l : Filter ι} {A B : ι → Grid G}

/-- Spectral functional with the normalization of energy. -/
def L (s : SpecSky E S h) (a : Grid G) : ℂ :=
  ∑' p, (s.wt p : ℂ) * (a p).trace

private def tnorm (X : UDual G) : ℝ :=
  ‖(Matrix.traceLinearMap (Fin X.dim) ℂ ℂ).toContinuousLinearMap‖

private lemma norm_term {p} {z : ℝ} (ha : ‖a p‖ ≤ z) :
    ‖(s.wt p : ℂ) * (a p).trace‖ ≤ s.wt p * (tnorm p.1 * z) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (s.wt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (s.wt_nonneg _)
  exact ((Matrix.traceLinearMap _ ℂ ℂ).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

lemma Fast.summable (ha : s.Fast a) :
    Summable (fun p ↦ (s.wt p : ℂ) * (a p).trace) :=
  (ha.fades.sum tnorm (fun _ ↦ norm_nonneg _)).of_norm_bounded (fun _ ↦ norm_term le_rfl)

lemma Melts.L (ha : s.Melts l A a) : Tendsto (fun i ↦ s.L (A i)) l (𝓝 (s.L a)) := by
  obtain ⟨_,hf,he⟩ := ha.envelope
  refine tendsto_tsum_of_dominated_convergence (hf.sum tnorm (fun _ ↦ norm_nonneg _))
    (fun p ↦ ?_) (he.mono fun i hi p ↦ norm_term (hi p))
  by_cases h : s.wt p = 0
  · simp [h, tendsto_const_nhds]
  · exact tendsto_const_nhds.mul
      (((Matrix.traceLinearMap _ ℂ ℂ).continuous_of_finiteDimensional.tendsto _).comp (ha.point p h))

lemma L_congr_trace (he : ∀ p, s.wt p ≠ 0 → (a p).trace = (b p).trace) :
    s.L a = s.L b :=
  tsum_congr fun p ↦ by by_cases h : s.wt p = 0; simp [h]; rw [he p h]

lemma L_add (ha : s.Fast a) (hb : s.Fast b) : s.L (a+b) = s.L a + s.L b := by
  simpa [L, mul_add] using ha.summable.tsum_add hb.summable

variable (s) in
@[simp] lemma L_zero : s.L 0 = 0 := by simp [L]

lemma L_smul (s : SpecSky E S h) (x : ℂ) (a : Grid G) : s.L (x • a) = x * s.L a := by
  simp [L, mul_left_comm _ x, tsum_mul_left]

lemma L_star (s : SpecSky E S h) (a : Grid G) : s.L (star a) = conj (s.L a) := by
  simp [L, Matrix.star_eq_conjTranspose, Complex.conj_tsum]

/-- Twice the symmetric pairing. -/
def cross (s : SpecSky E S h) (a b : Grid G) : ℝ :=
  2 * (s.L (b * star a)).re

section
variable (s) (a b : Grid G)

lemma cross_comm : s.cross a b = s.cross b a := by
  simpa [cross] using congrArg (fun z : ℂ ↦ 2 * z.re) (s.L_star (a * star b))

@[simp] lemma cross_zero_left : s.cross 0 b = 0 := by simp [cross]
@[simp] lemma cross_zero_right : s.cross a 0 = 0 := by simp [cross]

lemma cross_smul_right (x : ℝ) : s.cross a (x • b) = x * s.cross a b := by
  have h : (x • b) * star a = (x : ℂ) • (b * star a) := by simp
  simp only [cross, h, L_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

end

lemma cross_add_right (ha : Mild a) (hb : s.Fast b) (hc : s.Fast c) :
    s.cross a (b+c) = s.cross a b + s.cross a c := by
  rw [cross, add_mul, L_add (hb.mul_right ha.star) (hc.mul_right ha.star),
    Complex.add_re, mul_add]
  rfl

lemma cross_add_left (ha : Mild a) (hb : Mild b) (hc : s.Fast c) :
    s.cross (a+b) c = s.cross a c + s.cross b c := by
  rw [cross, star_add, mul_add, L_add (hc.mul_right ha.star) (hc.mul_right hb.star),
    Complex.add_re, mul_add]
  rfl

lemma Melts.cross (hb : s.Melts l B b) (ha : s.Drifts l A a) :
    Tendsto (fun i ↦ s.cross (A i) (B i)) l (𝓝 (s.cross a b)) :=
  tendsto_const_nhds.mul ((Complex.continuous_re.tendsto _).comp (hb.mul_right ha.star).L)

/-- Quadratic form in the finite case. -/
def q (s : SpecSky E S h) (a : Grid G) : ℝ := s.cross a a / 2

lemma Melts.q (ha : s.Melts l A a) : Tendsto (fun i ↦ s.q (A i)) l (𝓝 (s.q a)) :=
  (ha.cross ha.drifts).div_const _

@[simp] lemma q_zero (s : SpecSky E S h) : s.q 0 = 0 := by simp [q]

lemma q_smul (s : SpecSky E S h) (x : ℝ) (a : Grid G) : s.q (x • a) = x^2 * s.q a := by
  rw [q, q, cross_smul_right, cross_comm, cross_smul_right]
  ring

lemma q_add (ha : s.Fast a) (hb : s.Fast b) :
    s.q (a+b) = s.q a + s.q b + s.cross a b := by
  rw [q, q, q, cross_add_right (ha.add hb).mild ha hb, cross_add_left ha.mild hb.mild ha,
    cross_add_left ha.mild hb.mild hb, s.cross_comm b]
  ring

def term (s : SpecSky E S h) (a : Grid G) (p : StarIndex G) : ℝ := s.wt p * ‖a p‖ ^ 2

lemma term_nonneg (s : SpecSky E S h) (a p) : 0 ≤ s.term a p :=
  mul_nonneg (s.wt_nonneg _) (sq_nonneg _)

open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
private lemma trace_square_aux {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (X * Xᴴ).trace = (‖X‖:ℂ)^2 := by
  rw [← Matrix.frobenius_inner_eq_trace]
  exact inner_self_eq_norm_sq_to_K _

lemma trace_square {n : Type*} [Fintype n] (X : Matrix n n ℂ) :
    (X * Xᴴ).trace = (‖X‖:ℂ)^2 :=
  trace_square_aux X

lemma Fast.hasSum (ha : s.Fast a) : HasSum (s.term a) (s.q a) := by
  simp only [q, cross, mul_div_cancel_left₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  unfold term
  simpa only [L, Pi.mul_apply, Pi.star_apply, Matrix.star_eq_conjTranspose,
    trace_square, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.reCLM_apply] using
    (Complex.reCLM.hasSum (ha.mul_right ha.mild.star).summable.hasSum)

lemma Fast.nonneg (ha : s.Fast a) : 0 ≤ s.q a := by
  rw [← ha.hasSum.tsum_eq]
  exact tsum_nonneg (s.term_nonneg _)

/-- Extended quadratic form. -/
def Q (s : SpecSky E S h) (a : Grid G) : ℝ≥0∞ := ∑' p, ENNReal.ofReal (s.term a p)

lemma Fast.Q_eq (ha : s.Fast a) : s.Q a = ENNReal.ofReal (s.q a) := by
  rw [← ha.hasSum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (s.term_nonneg _) ha.hasSum.summable]
  rfl

lemma Fast.coe_Q (ha : s.Fast a) : (s.Q a : EReal) = s.q a := by
  rw [ha.Q_eq, EReal.coe_ennreal_ofReal, max_eq_left ha.nonneg]

private lemma hasSum_mode {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (X : UDual G) {f : StarIndex G → V}
    (hf : ∀ p, p.1 ≠ X → f p = 0) (hi : Integrable (fun t ↦ f (X,t)) (s.M X)) :
    HasSum (fun p ↦ s.wt p • f p)
      ((1/(4*π) * X.dim) • ∫ t, f (X,t) ∂s.M X) := by
  have hj : Injective (fun t : ℝ ↦ (X,t)) := by intro; simp
  refine (hj.hasSum_iff (fun p hp ↦ ?_)).mp ?_
  · rw [hf, smul_zero]
    exact fun he ↦ hp ⟨p.2, Prod.ext he.symm rfl⟩
  · simpa only [comp_def, wt, ← mul_smul] using
      ((s.pure X).hasSum_integral hi).const_smul (1/(4*π) * X.dim)

lemma fades_mode (X : UDual G) {f : StarIndex G → ℝ} (h0 : 0 ≤ f)
    (hm : ∃ c : UDual G → ℝ, ∀ p, f p ≤ c p.1)
    (hf : ∀ p, p.1 ≠ X → f p = 0) (hi : Integrable (fun t ↦ f (X,t)) (s.M X)) :
    s.Fades f :=
  ⟨h0,hm,fun r _ ↦ (hasSum_mode X (f := fun p ↦ r p.1 * f p)
    (fun p hp ↦ by rw [hf p hp, mul_zero]) (hi.const_mul (r X))).summable⟩

lemma fast_mode (X : UDual G) (hm : Mild a)
    (hf : ∀ p, p.1 ≠ X → a p = 0) (hi : Integrable (fun t ↦ show X.Mat from a (X,t)) (s.M X)) :
    s.Fast a :=
  fades_mode X (fun _ ↦ norm_nonneg _) hm
    (fun p hp ↦ by rw [hf p hp, norm_zero]) hi.norm

lemma L_mode (X : UDual G) (hf : ∀ p, p.1 ≠ X → a p = 0)
    (hi : Integrable (fun t ↦ (a (X,t)).trace) (s.M X)) :
    s.L a = (1/(4*π) * X.dim) • ∫ t, (a (X,t)).trace ∂s.M X := by
  simpa only [L, Complex.real_smul] using (hasSum_mode X (f := fun p ↦ (a p).trace)
    (fun p hp ↦ by rw [hf p hp, Matrix.trace_zero]) hi).tsum_eq

end SpecSky
end OAI.NumberTheory.Langlands.ArithmeticIntersections

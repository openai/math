module

public import OAI.ArithmeticGeometry.Langlands.LAND.Pool.ProbWave

/-!
# LAND Gaussianization from swap laws

`Pool` gives real laws and fresh-slot pair laws, plus ability to duplicate
and average. `Pool.Wave` gives a distinguished family additive in time
(in a weak sense for differences), such that a fresh-slot difference
is Gaussian with the expected second moment. The results `Wave.gaussian`,
`Wave.independent` show the wave is itself Gaussian and pairs independently
with any fresh-slot label.

Method: Pairings are PSD by duplication; the wave linear test is null
for this pairing. Sign flips on a time-u increment thus change characteristic
functions only to third order, bounded via Gaussian difference moments.
Subdividing lets us freely flip signs, so testing a wave is equivalent
to testing a wave half-duration difference, proving Gaussianization.
Then centered phases are null by comparison with Gaussian difference,
giving independence.

-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Pool

open Real

private theorem extCos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (L : StrongDual ℝ E) (p : ℝ),
      ∫ z, cos (L z + p) ∂μ = ∫ z, cos (L z + p) ∂ν) : μ = ν := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have eqn (m : Measure E) [IsFiniteMeasure m] :
      charFunDual m L = (↑(∫ z, cos (L z) ∂m) : ℂ)
        + ↑(∫ z, sin (L z) ∂m) * Complex.I := by
    rw [charFunDual_apply, ← integral_complex_ofReal, ← integral_complex_ofReal,
      ← integral_mul_const, ← integral_add]
    · simp only [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    · exact (int_cos L.continuous.measurable).ofReal
    · exact ((lp_sin L.continuous.measurable).integrable (by norm_num)).ofReal.mul_const _
  have hc := h L 0
  have hs := h L (-(π / 2))
  simp only [add_zero] at hc
  simp only [← sub_eq_add_neg, cos_sub_pi_div_two] at hs
  rw [eqn, eqn, hc, hs]

variable {A : Type*} {P : Pool A}

namespace Test

attribute [local fun_prop] meas

variable (x y : P.Test)

private def mean := ∫ z, x.f z ∂(P.law x.a)

private def center : P.Test where
  a := x.a
  f z := x.f z - x.mean
  meas := by fun_prop
  lp := x.lp.sub (memLp_const _)

private theorem center_mean : x.center.mean = 0 := by
  change ∫ z, x.f z - x.mean ∂(P.law x.a) = 0
  rw [integral_sub (x.lp.integrable (by norm_num)) (integrable_const _)]
  simp [mean]

private theorem center_left : x.center.cross y = x.cross y - x.mean * y.mean := by
  change ∫ z, (x.f z.1 - x.mean) * y.f z.2 ∂(P.pair x.a y.a) = _
  simp_rw [sub_mul]
  rw [integral_sub, integral_const_mul, integral_eq (P.law_snd _ _) y.f]
  · rfl
  · exact integrable_prod (x.mem (P.law_fst _ _)) (y.mem (P.law_snd _ _))
  · exact ((y.mem (P.law_snd _ _)).integrable (by norm_num)).const_mul _

private theorem center_self :
    x.center.cross x.center = x.cross x - x.mean * x.mean := by
  rw [center_left, center_mean, mul_zero, sub_zero, cross_swap, center_left]

private theorem factor (h : x.center.cross x.center = 0) :
    x.cross y = x.mean * y.mean :=
  sub_eq_zero.mp (x.center_left y ▸ x.center.null y h)

end Test

namespace Wave

variable {e : ℚ≥0 → A} {q : ℝ≥0} (w : P.Wave e q)

include w

private theorem with_zero (a : A) : P.diff a (e 0) = P.law a := by
  have lp : MemLp Prod.snd 2 (P.pair a (e 0)) :=
    (memLp_iff (P.law_snd _ _) measurable_id).mp (w.lp 0)
  have h0 : ∫ z, z.2 ^ 2 ∂(P.pair a (e 0)) = 0 := by
    rw [integral_eq (P.law_snd _ _) (fun z => z ^ 2), w.energy]
    simp
  rw [← P.map_fst a (e 0)]
  apply Measure.map_congr
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) lp.integrable_sq).mp h0] with z hz
  rw [show z.2 = 0 from sq_eq_zero_iff.mp hz, sub_zero]

/-- The wave itself is Gaussian. -/
theorem gaussian (t) : P.law (e t) = gaussianReal 0 (q * t) := by
  apply extCos
  intro L p
  have h := w.cos_diff (L 1) p (t / 2) 0 (t / 2)
  rw [add_halves, w.with_zero, zero_add, w.swap,
      show 2 * q * ((t / 2 : ℚ≥0) : ℝ≥0) = q * t by push_cast; ring] at h
  have hL (z : ℝ) : L 1 * z = L z := by
    rw [mul_comm]
    simpa using (L.map_smul z (1 : ℝ)).symm
  simpa only [hL] using h

private theorem prod_diff (t) :
    ((P.law (e t)).prod (P.law (e t))).map (fun z => z.1 - z.2) = P.diff (e t) (e t) := by
  rw [w.gaussian, w.swap]
  let μ := gaussianReal 0 (q * t)
  calc
    _ = (μ.map id).conv (μ.map (fun z => -z)) := by
      rw [Measure.conv, Measure.map_prod_map _ _ measurable_id (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      simp only [sub_eq_add_neg]
      rfl
    _ = _ := by
      unfold μ
      rw [Measure.map_id, gaussianReal_map_neg, gaussianReal_conv_gaussianReal,
        neg_zero, add_zero, ← two_mul, mul_assoc]

end Wave

private theorem split {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    ∫ z, cos (f z.1 - g z.2) ∂μ =
      (∫ z, cos (f z.1) * cos (g z.2) ∂μ) +
      (∫ z, sin (f z.1) * sin (g z.2) ∂μ) := by
  simp_rw [cos_sub]
  exact integral_add
    (integrable_prod (lp_cos (by fun_prop)) (lp_cos (by fun_prop)))
    (integrable_prod (lp_sin (by fun_prop)) (lp_sin (by fun_prop)))

private def c (P : Pool A) (a : A) (b p : ℝ) : P.Test :=
  ⟨a, fun z => cos (b * z + p), by fun_prop, lp_cos (by fun_prop)⟩

private def s (P : Pool A) (a : A) (b p : ℝ) : P.Test :=
  ⟨a, fun z => sin (b * z + p), by fun_prop, lp_sin (by fun_prop)⟩

private theorem paired_iff (a d : A) (b p b' p' : ℝ) :
    (∫ z, cos ((b * z.1 + p) - (b' * z.2 + p')) ∂(P.pair a d) =
      ∫ z, cos ((b * z.1 + p) - (b' * z.2 + p')) ∂((P.law a).prod (P.law d))) ↔
    (P.c a b p).cross (P.c d b' p') + (P.s a b p).cross (P.s d b' p') =
      (P.c a b p).mean * (P.c d b' p').mean + (P.s a b p).mean * (P.s d b' p').mean := by
  have hf : Measurable (fun z => b * z + p) := by fun_prop
  have hg : Measurable (fun z => b' * z + p') := by fun_prop
  rw [split hf hg, split hf hg,
    integral_prod_mul (fun z => cos (b * z + p)) (fun z => cos (b' * z + p')),
    integral_prod_mul (fun z => sin (b * z + p)) (fun z => sin (b' * z + p'))]
  rfl

private theorem self_factor (x y : P.Test)
    (h : x.cross x + y.cross y = x.mean * x.mean + y.mean * y.mean)
    (z v : P.Test) :
    x.cross z + y.cross v = x.mean * z.mean + y.mean * v.mean := by
  have hsum : x.center.cross x.center + y.center.cross y.center = 0 := by
    rw [x.center_self, y.center_self]
    linarith
  have hzero := (add_eq_zero_iff_of_nonneg x.center.nonneg y.center.nonneg).mp hsum
  rw [x.factor z hzero.1, y.factor v hzero.2]

private theorem independent_of_diff (a : A)
    (h : ((P.law a).prod (P.law a)).map (fun z => z.1 - z.2) = P.diff a a)
    (d : A) : P.pair a d = (P.law a).prod (P.law d) := by
  apply extCos
  intro L p
  let b := L (1, 0)
  let b' := -L (0, 1)
  have hL (z : ℝ × ℝ) :
      L z + p = (b * z.1 + p) - (b' * z.2 + 0) := by
    have hi : z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) = z := by ext <;> simp
    apply_fun L at hi
    rw [map_add, map_smul, map_smul] at hi
    rw [← hi]
    simp only [smul_eq_mul, b, b']
    ring
  simp_rw [hL]
  apply (paired_iff ..).mpr
  apply self_factor
  apply (paired_iff ..).mp
  simp_rw [add_sub_add_right_eq_sub, ← mul_sub]
  rw [integral_eq (P.law_diff a a) (fun z => cos (b * z)), ← h,
    integral_map (by fun_prop) (by fun_prop)]

/-- A wave is independent of every label in a fresh slot. -/
theorem Wave.independent {e : ℚ≥0 → A} {q : ℝ≥0} (w : P.Wave e q) (t : ℚ≥0) (a : A) :
    P.pair (e t) a = (P.law (e t)).prod (P.law a) :=
  independent_of_diff _ (w.prod_diff t) a

end Pool
end OAI.ArithmeticGeometry.Langlands.LAND

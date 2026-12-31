module

public import OAI.ArithmeticGeometry.Langlands.LAND.Pool.ProbPool
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Gaussian waves: infinitesimal sign flip
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace Pool

variable {A : Type*} (P : Pool A)

/-- Difference law in two slots. -/
def diff (a b : A) := (P.pair a b).map (fun z => z.1 - z.2)

theorem law_diff (a b : A) : HasLaw (fun z => z.1 - z.2) (P.diff a b) (P.pair a b) :=
  ⟨by fun_prop, rfl⟩

instance (a b : A) : IsProbabilityMeasure (P.diff a b) :=
  (P.law_diff a b).isProbabilityMeasure_iff.mp inferInstance

/-- Temporal slots with Gaussian difference laws. Variance `q*t`. -/
structure Wave (e : ℚ≥0 → A) (q : ℝ≥0) : Prop where
  lp : ∀ t, MemLp id 2 (P.law (e t))
  energy : ∀ t, ∫ x, x ^ 2 ∂(P.law (e t)) = q * (t : ℝ)
  swap : ∀ t, P.diff (e t) (e t) = gaussianReal 0 (2 * q * t)
  /-- Appending u with either sign to (s − t) grows either s or t. -/
  extend : ∀ s t u, ∃ a,
    (P.pair a (e u)).map (fun z => z.1 + z.2) = P.diff (e (s + u)) (e t) ∧
    P.diff a (e u) = P.diff (e s) (e (t + u))

section

open Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ}

theorem lp_cos (h : Measurable g) : MemLp (fun z => cos (g z)) 2 μ :=
  .of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun _ => abs_cos_le_one _)

theorem lp_sin (h : Measurable g) : MemLp (fun z => sin (g z)) 2 μ :=
  .of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun _ => abs_sin_le_one _)

theorem int_cos (h : Measurable g) : Integrable (fun z => cos (g z)) μ :=
  (lp_cos h).integrable (by norm_num)

end

theorem coe_time (t : ℚ≥0) : ((t : ℝ≥0) : ℝ) = t :=
  map_nnratCast NNReal.toRealHom t

namespace Wave

variable {P} {e : ℚ≥0 → A} {q : ℝ≥0} (w : P.Wave e q)

open Real

private theorem gauss_sq (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa only [id, integral_id_gaussianReal, sub_zero] using h

private def x (t : ℚ≥0) : P.Test where
  a := e t
  f := id
  meas := measurable_id
  lp := w.lp t

/-- The scalar readout itself is null for fresh-slot pairing. -/
private theorem nullX (t) : (x w t).cross (x w t) = 0 := by
  have h : ∫ z, (-1 * z.1 + z.2) ^ 2 ∂(P.pair (e t) (e t)) = ((2 * q * t : ℝ≥0) : ℝ) := by
    simp_rw [show ∀ a b : ℝ, (-1 * a + b) ^ 2 = (a - b) ^ 2 by intros; ring]
    rw [integral_eq (P.law_diff _ _) (fun z => z ^ 2), w.swap, gauss_sq]
  push_cast at h
  rw [coe_time] at h
  replace h := ((x w t).sq_add (x w t) (-1)).symm.trans h
  rw [show (x w t).energy = _ from w.energy t] at h
  linarith

-- Bound the sine remainder through the Gaussian third absolute moment.
-- Tangent to |x|³ versus |x−y|³; downweight using remainder / |x|³ so
-- that even the tangent-slope is bounded. The linear term has expectation
-- zero by pairing nullity in y. No third moment assumption needed.
private def remn (b z : ℝ) := |b * z - sin (b * z)|

private def slope (b z : ℝ) := 3 * remn b z / z

private theorem slope_bound (b z : ℝ) : |slope b z| ≤ 6 * |b| := by
  by_cases hz : z = 0
  · simp [slope, hz]
  rw [slope, remn, abs_div, abs_mul, abs_abs, div_le_iff₀ (abs_pos.mpr hz)]
  calc _ ≤ |(3 : ℝ)| * (|b * z| + |b * z|) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add le_rfl abs_sin_le_abs)) (abs_nonneg _)
       _ = _ := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring

private theorem tangent (b z y : ℝ) :
    remn b z ≤ (|b| ^ 3 / 6) * |z - y| ^ 3 + slope b z * y := by
  by_cases hz : z = 0
  · simp only [remn, slope, hz, mul_zero, sin_zero, sub_zero, abs_zero, div_zero, zero_mul, add_zero]
    positivity
  let r := y / z
  have hr : 1 - 3 * r ≤ |1 - r| ^ 3 := by
    nlinarith only [le_abs_self (1 - r),
      show 0 ≤ (|1 - r| - 1) ^ 2 * (|1 - r| + 2) by positivity]
  rw [← sub_le_iff_le_add]
  calc
    _ = remn b z * (1 - 3 * r) := by unfold slope r; ring
    _ ≤ (|b * z| ^ 3 / 6) * |1 - r| ^ 3 :=
      mul_le_mul_of_nonneg_left hr (abs_nonneg _) |>.trans
        (mul_le_mul_of_nonneg_right (abs_sub_sin_le _) (by positivity))
    _ = _ := by
      rw [show z - y = z * (1 - r) by unfold r; field_simp, abs_mul, abs_mul]
      ring

private def bound (b : ℝ) (v : ℝ≥0) : ℝ :=
  |b| ^ 3 / 6 * ∫ x, |x| ^ 3 ∂(gaussianReal 0 v)

include w in
private theorem rem_le (b : ℝ) (t) :
    ∫ z, remn b z ∂(P.law (e t)) ≤ bound b (2 * q * t) := by
  let S : P.Test :=
    ⟨e t, slope b, by unfold slope remn; fun_prop,
      .of_bound (by apply Measurable.aestronglyMeasurable; unfold slope remn; fun_prop) _
        (Filter.Eventually.of_forall (slope_bound b))⟩
  have hS : ∫ z, slope b z.1 * z.2 ∂(P.pair (e t) (e t)) = 0 :=
    (S.cross_swap (x w t)).trans ((x w t).null S (nullX w t))
  have hdiff := P.law_diff (e t) (e t)
  rw [w.swap] at hdiff
  have hI : Integrable (fun z => |z.1 - z.2| ^ 3) (P.pair (e t) (e t)) :=
    MemLp.integrable_norm_pow (p := 3) (f := fun z : ℝ × ℝ => z.1 - z.2)
      ((memLp_iff hdiff measurable_id).mp
        (by simpa using memLp_id_gaussianReal (μ := 0) (v := 2 * q * t) 3)) (by decide)
  have hJ : Integrable (fun z => slope b z.1 * z.2) (P.pair (e t) (e t)) :=
    integrable_prod (S.mem (P.law_fst _ _)) ((x w t).mem (P.law_snd _ _))
  rw [← integral_eq (P.law_fst (e t) (e t)) (remn b) (by unfold remn; fun_prop)]
  calc
    _ ≤ ∫ z, |b| ^ 3 / 6 * |z.1 - z.2| ^ 3 + slope b z.1 * z.2 ∂(P.pair (e t) (e t)) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        ((hI.const_mul _).add hJ) (Filter.Eventually.of_forall fun _ => tangent ..)
    _ = _ := by
      rw [integral_add (hI.const_mul _) hJ, hS, add_zero, integral_const_mul,
        integral_eq hdiff (fun x => |x| ^ 3)]
      rfl

include w in
private theorem sign (b p : ℝ) (a : A) (t : ℚ≥0) :
    |(∫ z, cos (b * (z.1 + z.2) + p) ∂(P.pair a (e t))) -
      (∫ z, cos (b * (z.1 - z.2) + p) ∂(P.pair a (e t)))| ≤
      2 * bound b (2 * q * t) := by
  let S : P.Test := ⟨a, fun z => sin (b * z + p), by fun_prop, lp_sin (by fun_prop)⟩
  have hS : ∫ z, sin (b * z.1 + p) * z.2 ∂(P.pair a (e t)) = 0 :=
    (S.cross_swap (x w t)).trans ((x w t).null S (nullX w t))
  have hX : MemLp Prod.snd 2 (P.pair a (e t)) := (x w t).mem (P.law_snd _ _)
  have hJ := integrable_prod (S.mem (P.law_fst _ _)) hX
  have hI : Integrable (fun z => remn b z.2) (P.pair a (e t)) :=
    by
      have hs := (lp_sin (μ := P.pair a (e t)) (g := fun z => b * z.2)
        (by fun_prop)).integrable (by norm_num)
      have hi : Integrable (fun z => b * z.2 - sin (b * z.2)) (P.pair a (e t)) := by
        simpa only [Pi.sub_def] using ((hX.const_mul b).integrable (by norm_num)).sub hs
      simpa only [remn, norm_eq_abs] using hi.norm
  have h0 := congrArg ((2 * b) * ·) hS
  rw [mul_zero, ← integral_const_mul] at h0
  rw [← integral_sub, ← add_zero (∫ z, _ ∂_), ← h0, ← integral_add]
  · calc
      _ ≤ ∫ z, 2 * remn b z.2 ∂(P.pair a (e t)) := by
        rw [← Real.norm_eq_abs]
        apply norm_integral_le_of_norm_le (hI.const_mul _)
        filter_upwards with z
        rw [show b * (z.1 + z.2) + p = (b * z.1 + p) + b * z.2 by ring,
          show b * (z.1 - z.2) + p = (b * z.1 + p) - b * z.2 by ring, cos_add, cos_sub, norm_eq_abs]
        calc _ = |sin (b * z.1 + p) * (2 * (b * z.2 - sin (b * z.2)))| := by apply congrArg abs; ring
             _ = |sin (b * z.1 + p)| * (2 * remn b z.2) := by
               rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; rfl
             _ ≤ _ := mul_le_of_le_one_left (by unfold remn; positivity) (abs_sin_le_one _)
      _ ≤ _ := by
        rw [integral_const_mul,
          integral_eq (P.law_snd a (e t)) (remn b) (by unfold remn; fun_prop)]
        gcongr
        exact rem_le w b t
  · exact (int_cos (by fun_prop)).sub (int_cos (by fun_prop))
  · exact hJ.const_mul _
  · exact int_cos (by fun_prop)
  · exact int_cos (by fun_prop)

-- Quartering a duration divides the error by eight.
private theorem quarter (b : ℝ) (v : ℝ≥0) :
    bound b (v / 4) = bound b v / 8 := by
  have h : HasLaw (fun x => 1 / 2 * x) (gaussianReal 0 (v / 4)) (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    push_cast
    ring
  unfold bound
  rw [← integral_eq h (fun z => |z| ^ 3)]
  simp_rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow, integral_const_mul]
  ring

open Filter in
private theorem subdivide (f : ℚ≥0 → ℚ≥0 → ℝ) (c : ℚ≥0 → ℝ)
    (hq : ∀ u, c (u / 4) = c u / 8)
    (h : ∀ s t u, |f (s + u) t - f s (t + u)| ≤ c u)
    (s t u : ℚ≥0) : f (s + u) t = f s (t + u) := by
  let D (d : ℚ≥0 → ℝ) := ∀ s t u, |f (s + u) t - f s (t + u)| ≤ d u
  have half {d} (hd : D d) : D (fun u => 2 * d (u / 2)) := by
    intro x y v
    apply le_trans (abs_sub_le _ (f (x + v / 2) (y + v / 2)) _)
    simp only [two_mul]
    apply add_le_add
    · simpa only [add_assoc, add_halves] using hd (x + v / 2) y (v / 2)
    · simpa only [add_assoc, add_halves] using hd x (y + v / 2) (v / 2)
  have hn (n : ℕ) : D (fun v => c v * (1 / 2) ^ n) := by
    induction n with
    | zero => intro x y v; simpa using h x y v
    | succ n ih =>
      intro x y v
      refine (half (half ih) x y v).trans_eq ?_
      dsimp only
      rw [show v / 2 / 2 = v / 4 by ring, hq]
      ring
  have lim : Tendsto (fun n : ℕ => c u * (1 / 2) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (c u)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto lim (Eventually.of_forall fun n => hn n s t u)))

include w in
theorem cos_diff (b p : ℝ) (s t u : ℚ≥0) :
    ∫ z, cos (b * z + p) ∂(P.diff (e (s + u)) (e t)) =
    ∫ z, cos (b * z + p) ∂(P.diff (e s) (e (t + u))) := by
  refine subdivide (fun v v' => ∫ z, cos (b * z + p) ∂(P.diff (e v) (e v')))
    (fun u => 2 * bound b (2 * q * u)) ?_ ?_ s t u
  · intro v
    push_cast
    rw [← mul_div_assoc, quarter]
    ring
  · intro x y v
    obtain ⟨a, h, g⟩ := w.extend x y v
    rw [← h, ← g, integral_map (by fun_prop) (by fun_prop), diff,
      integral_map (by fun_prop) (by fun_prop)]
    exact sign w b p a v

end Pool.Wave
end OAI.ArithmeticGeometry.Langlands.LAND

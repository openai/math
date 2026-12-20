module

public import OAI.NumberTheory.HeckeWeil.Prism.Wire.Recenter
import OAI.NumberTheory.HeckeWeil.Window.Density

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

open T OAI.NumberTheory.Transcendence.Tensor Real MeasureTheory
open scoped RealInnerProductSpace

variable {R : Type}
variable (v : Studio R)

open ProbabilityTheory

lemma ideal_eval (f : Plane → ℝ) (hf : Integrable f (stdGaussian Plane)) :
    Integrable (fun p => idealPDF p * f p.2) coneVolume ∧
    (∫ p, idealPDF p * f p.2 ∂coneVolume) = ∫ z, f z ∂stdGaussian Plane := by
  let g (x : ℝ) := rexp (-x)
  let h z := Win.Phys.rho z * f z
  have eq (p) : idealPDF p * f p.2 = g p.1 * h p.2 := by
    simp only [idealPDF, U, g, h, Win.Phys.rho, neg_add, exp_add, neg_div]; ring
  have e : ∫ x in Set.Ioi 0, g x = 1 := by unfold g; rw [integral_exp_neg_Ioi]; simp
  have ig : IntegrableOn g (Set.Ioi 0) :=
    of_not_not fun i => one_ne_zero (e.symm.trans (integral_undef i))
  simp only [eq, coneVolume]
  refine ⟨ig.integrable.mul_prod (Win.Phys.integrable_rho_iff.mpr hf), ?_⟩
  rw [integral_prod_mul, e, one_mul]
  exact Win.Phys.integral_rho _

/-- Site in physical units in Plane. -/
def rod (x : Setting) (i : Bool) := v.r • x i

/-- Tape maximum test. -/
def test (x) (s : ℝ) (z : Plane) :=
  max (s * ⟪v.rod x false, z⟫) (s * ⟪v.rod x true, z⟫ - v.s)

/-- Expected maximum after scaling. -/
def quoteAt (x s) := ∫ z, v.test x s z ∂stdGaussian Plane

lemma field_eq (x y) (p) :
    v.fieldTest x y (v.focus p) =
      v.test x √v.δ p.2 - v.test y √v.δ p.2 + 2 * v.B := by
  have c (a) : v.chart a (v.focus p) = v.test a √v.δ p.2 := by
    simp [chart, pair, posn, cloud, focus, WithLp.prod_inner_apply, real_inner_smul_right,
      strike, test, rod, sub_eq_add_neg]
  simp [fieldTest, signal, c]; ring

private lemma edge_int (s : ℝ) (a : Plane) :
    Integrable (fun z => s * ⟪a, z⟫) (stdGaussian Plane) :=
  (IsGaussian.integrable_id.const_inner _).const_mul s

lemma test_int (x s) : Integrable (v.test x s) (stdGaussian Plane) :=
  (edge_int s _).sup ((edge_int s _).sub (integrable_const _))

lemma projection (a : Plane) :
    Measure.map (innerSL ℝ a) (stdGaussian Plane) =
      Measure.map (‖a‖ * ·) (gaussianReal 0 1) := by
  rw [IsGaussian.map_eq_gaussianReal, gaussianReal_map_const_mul,
    integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  rw [mul_zero]
  congr 1
  ext; simp

lemma quote_call (x s) :
    v.quoteAt x s = ∫ z, (v.r * dist (x false) (x true) * s * z - v.s)⁺ ∂gaussianReal 0 1 := by
  let a := v.rod x true - v.rod x false
  have n : ‖a‖ = v.r * dist (x false) (x true) := by
    rw [dist_comm, dist_eq_norm]
    simp [a, rod, ← smul_sub, norm_smul, abs_of_pos v.hr]
  let f (t : ℝ) := (s * t - v.s)⁺
  have eq (z) : v.test x s z - s * ⟪v.rod x false, z⟫ = f (innerSL ℝ a z) := by
    simp [f, a, test, posPart_def, ← max_sub_sub_right, mul_sub]
    grind
  calc
    _ = ∫ z, v.test x s z - s * ⟪v.rod x false, z⟫ ∂stdGaussian Plane := by
      have e : (∫ z, ⟪v.rod x false, z⟫ ∂stdGaussian Plane) = 0 :=
        integral_strongDual_stdGaussian (innerSL ℝ (v.rod x false))
      rw [integral_sub (v.test_int x s) (edge_int s _), integral_const_mul, e, mul_zero, sub_zero]
      rfl
    _ = ∫ z, f z ∂(stdGaussian Plane).map (innerSL ℝ a) := by
      rw [integral_map (by fun_prop) (by unfold f; fun_prop)]
      simp only [eq]
    _ = _ := by
      rw [projection, integral_map (by fun_prop) (by unfold f; fun_prop), n]
      refine integral_congr_ae (.of_forall fun z => ?_)
      unfold f; ring_nf

lemma quote_home (s) : v.quoteAt 0 s = (-v.s)⁺ := by simp [quote_call]

variable [WidthRules]

lemma W_nonneg : 0 ≤ v.W := width_nonneg _

lemma rod_le {x} (hx : v.Covers x) (i) : ‖v.rod x i‖ ≤ v.W := by
  calc
    _ = width {0, v.posn x i} := by simp [posn, cloud, width_pair, rod]
    _ ≤ _ := width_mono (by simp [Finset.insert_subset_iff, v.zero, hx i])

lemma test_spread {x} (hx : v.Covers x) (s t z) :
    |v.test x s z - v.test x t z| ≤ |s - t| * (v.W * ‖z‖) := by
  have b (i) : |s * ⟪v.rod x i, z⟫ - t * ⟪v.rod x i, z⟫| ≤ |s - t| * (v.W * ‖z‖) := by
    rw [← sub_mul, abs_mul]
    gcongr
    exact (abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (v.rod_le hx i) (norm_nonneg _))
  unfold test
  refine (abs_max_sub_max_le_max ..).trans (max_le (b false) ?_)
  simpa using b true

variable [Finite R] [Nonempty R]

lemma field_bound {x y} (hx : v.Covers x) (hy : v.Covers y) (p) :
    |v.fieldTest x y (v.focus p)| ≤ (2 * v.W) * v.δ * (1 + ‖p‖) := by
  have w := v.W_nonneg
  have d := v.δ_pos
  have z (a) : v.test a 0 p.2 = max 0 (-v.s) := by simp [test]
  have s {a} (ha : v.Covers a) :
      |v.test a √v.δ p.2 - max 0 (-v.s)| ≤ v.δ * (v.W * ‖p‖) := by
    rw [← z a]
    refine (v.test_spread ha _ _ _).trans ?_
    rw [sub_zero, abs_of_nonneg (sqrt_nonneg _)]
    gcongr
    · rw [sqrt_le_iff]; constructor <;> nlinarith [v.δ_one]
    · exact le_max_right _ _
  rw [field_eq, abs_le, B]
  constructor <;> linarith [abs_le.mp (s hx), abs_le.mp (s hy), mul_nonneg w d.le]

/-- Gaussian norm mean. -/
def moment := ∫ z : Plane, ‖z‖ ∂stdGaussian Plane

omit [WidthRules] in
lemma moment_nonneg : 0 ≤ moment := integral_nonneg fun _ => norm_nonneg _

lemma quote_spread {x} (hx : v.Covers x) :
    |v.quoteAt x √v.δ - v.quoteAt x √v.L| ≤ v.b * moment := by
  have e : |√v.δ - √v.L| ≤ v.D := by
    rw [δ, abs_of_nonneg (sub_nonneg.mpr
      (sqrt_le_sqrt (le_add_of_nonneg_right v.D_pos.le))), sub_le_iff_le_add]
    rw [sqrt_le_iff]
    constructor <;> nlinarith [sqrt_nonneg v.L, v.D_one, sq_sqrt v.L_nonneg]
  rw [quoteAt, quoteAt, ← integral_sub (v.test_int ..) (v.test_int ..), moment,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (IsGaussian.integrable_id.norm.const_mul _) ?_
  refine .of_forall fun z => (v.test_spread hx _ _ z).trans ?_
  change _ ≤ v.W * v.D * ‖z‖
  rw [mul_comm v.W v.D, mul_assoc]
  exact mul_le_mul_of_nonneg_right e (mul_nonneg v.W_nonneg (norm_nonneg _))

lemma readout_le [KernelAPI] {x y} (hx : v.Covers x) (hy : v.Covers y) :
    v.readout x y ≤ v.quoteAt x √v.L - v.quoteAt y √v.L + 2 * v.B +
      2 * v.W * readingC + 2 * v.b * moment := by
  let f z := v.test x √v.δ z - v.test y √v.δ z
  have i : Integrable f (stdGaussian Plane) := (v.test_int ..).sub (v.test_int ..)
  obtain ⟨j, e⟩ := ideal_eval (fun z => f z + 2 * v.B) (i.add (integrable_const _))
  rw [recenter]
  simp only [field_eq]
  refine (v.reading (by unfold f test; fun_prop) j
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) v.W_nonneg)
    (fun p => (v.field_eq x y p) ▸ v.field_bound hx hy p)).trans ?_
  change (∫ p, idealPDF p * (f p.2 + 2 * v.B) ∂coneVolume) + _ ≤ _
  rw [e, integral_add i (integrable_const _), integral_sub (v.test_int ..) (v.test_int ..),
    integral_const, probReal_univ, one_smul]
  change v.quoteAt x √v.δ - v.quoteAt y √v.δ + _ + _ ≤ _
  linarith [abs_le.mp (v.quote_spread hx), abs_le.mp (v.quote_spread hy)]

end OAI.NumberTheory.HeckeWeil.Prism.Wire.Studio

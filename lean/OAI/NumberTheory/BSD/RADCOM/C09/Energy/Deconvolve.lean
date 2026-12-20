module

public import OAI.NumberTheory.BSD.RADCOM.C09.Energy.Local

/-!
# Deconvolving positive quadratic angular features

For a sufficiently narrow bump, any product of two normalized wave
features is its convolution (weighted in log frequency) with a
uniformly bounded nonnegative function.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Quaternion RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.C09.Energy

variable {G : QGroup} {B : EvalBase}

namespace Deconvolve

abbrev V := ℝ × ℍ
abbrev Covec := V →L[ℝ] ℝ
abbrev Form := V →L[ℝ] V

def point (g : G) : V := (1,g)

@[simp] lemma norm_point (g : G) : ‖point g‖ = 1 := by simp [point, Prod.norm_def]

@[fun_prop] lemma continuous_point : Continuous (point (G := G)) := by
  unfold point; fun_prop

def lin (q : ℍ) : Covec :=
  ContinuousLinearMap.fst ℝ ℝ ℍ +
    (4 : ℝ) • (innerSL ℝ q).comp (ContinuousLinearMap.snd ℝ ℝ ℍ)

lemma lin_apply (q : ℍ) (x : V) : lin q x = x.1 + 4 * ⟪x.2, q⟫ := by
  rw [real_inner_comm]; rfl

lemma norm_lin {q : ℍ} (hq : ‖q‖ ≤ 1/8) : ‖lin q‖ ≤ 3/2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [lin_apply, Real.norm_eq_abs]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h₁ : |x.1| ≤ ‖x‖ := le_max_left ..
  have h₂ : |⟪x.2,q⟫| ≤ ‖x‖ * (1/8) :=
    (abs_real_inner_le_norm ..).trans
      (mul_le_mul (le_max_right ..) hq (norm_nonneg _) (norm_nonneg _))
  linarith

lemma half_le_lin {q : ℍ} (hq : ‖q‖ ≤ 1/8) (g : G) : 1/2 ≤ lin q (point g) := by
  rw [lin_apply]
  have h := abs_le.mp (abs_real_inner_le_norm (g : ℍ) q)
  rw [QGroup.norm_coe, one_mul] at h
  simp only [point]; linarith

def vec (r : ℍ) : V := (1, (4 : ℝ) • star r)

lemma norm_vec {r : ℍ} (h : ‖r‖ ≤ 1/8) : ‖vec r‖ ≤ 1 := by
  simp [vec, Prod.norm_def, norm_smul]
  linarith

def form (q r : ℍ) : Form := (lin q).smulRight (vec r)

lemma norm_form {q r : ℍ} (hq : ‖q‖ ≤ 1/8) (hr : ‖r‖ ≤ 1/8) :
    ‖form q r‖ ≤ 2 := by
  rw [form, ContinuousLinearMap.norm_smulRight_apply]
  exact (mul_le_mul (norm_lin hq) (norm_vec hr) (norm_nonneg _) (by norm_num)).trans (by norm_num)

def pair (g : G) : Covec :=
  ContinuousLinearMap.fst ℝ ℝ ℍ +
    (innerSL ℝ (star (g : ℍ))).comp (ContinuousLinearMap.snd ℝ ℝ ℍ)

lemma pair_apply (g : G) (x : V) :
    pair g x = x.1 + ⟪x.2, star (g : ℍ)⟫ := by rw [real_inner_comm]; rfl

lemma pair_vec (g : G) (r : ℍ) : pair g (vec r) = lin r (point g) := by
  rw [pair_apply, lin_apply]
  simp only [vec, point, real_inner_smul_left]
  rw [Quaternion.inner_def, Quaternion.inner_def, star_star,
    Quaternion.re_mul, Quaternion.re_mul]
  ring

lemma pair_point (g h : G) (x : V) :
    pair h (x * point g) = pair (g*h) x := by
  rw [pair_apply, pair_apply, Quaternion.inner_def, Quaternion.inner_def, star_star, star_star]
  change x.1 * 1 + (x.2 * (g : ℍ) * (h : ℍ)).re = _
  rw [mul_assoc, mul_one]
  rfl

def eval (g : G) : Form →L[ℝ] ℝ :=
  (pair g).comp (ContinuousLinearMap.apply ℝ V (point g))

lemma eval_apply (g : G) (A : Form) : eval g A = pair g (A (point g)) := rfl

lemma abs_eval_le (g : G) (A : Form) : |eval g A| ≤ 2 * ‖A‖ := by
  rw [eval_apply, pair_apply]
  have h (x : V) : |⟪x.2, star (g : ℍ)⟫| ≤ ‖x‖ := by
    refine (abs_real_inner_le_norm ..).trans ?_
    rw [norm_star, QGroup.norm_coe, mul_one]
    exact le_max_right ..
  have h' := A.le_opNorm (point g)
  rw [norm_point, mul_one] at h'
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add ((le_max_left ..).trans h') ((h _).trans h'))

@[fun_prop] lemma continuous_eval (A : Form) : Continuous (fun g : G => eval g A) := by
  simp only [eval_apply, pair_apply]
  fun_prop

lemma eval_form (q r : ℍ) (g : G) :
    eval g (form q r) = lin q (point g) * lin r (point g) := by
  rw [eval_apply, form, ContinuousLinearMap.smulRight_apply, map_smul, pair_vec, smul_eq_mul]

/-- Insert a rotation in both arguments. -/
def pull (g : G) (A : Form) : Form :=
  ((ContinuousLinearMap.mul ℝ V).flip (point g)).comp
    (A.comp (ContinuousLinearMap.mul ℝ V (point g)))

lemma pull_apply (g : G) (A : Form) (x : V) :
    pull g A x = A (point g * x) * point g := rfl

lemma eval_pull (g h : G) (A : Form) :
    eval h (pull g A) = eval (g * h) A := by
  rw [eval_apply, pull_apply, pair_point, eval_apply,
    show point g * point h = point (g * h) by exact Prod.ext (one_mul _) rfl]

lemma continuous_pull (A : Form) (x : V) : Continuous (fun g : G => pull g A x) := by
  simp only [pull_apply]
  fun_prop

lemma pull_bound (g : G) (A : Form) :
    ‖pull g A - A‖ ≤ 2 * ‖point g - 1‖ * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [sub_apply, pull_apply,
    show A (point g * x) * point g - A x =
      A ((point g - 1) * x) * point g + A x * (point g - 1) by
      rw [sub_mul, one_mul, map_sub, sub_mul, mul_sub, mul_one]
      abel]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_mul_le ..) (norm_mul_le ..)).trans
  rw [norm_point, mul_one]
  apply (add_le_add (A.le_opNorm _) (mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _))).trans
  apply (add_le_add_left (mul_le_mul_of_nonneg_left (norm_mul_le ..) (norm_nonneg _)) _).trans
  exact le_of_eq (by ring)

lemma integrable_pull (U : Profile G) (A : Form) (x : V) :
    Integrable (fun z => (z.R * U z) • pull z.g⁻¹ A x) (kappa G) := by
  obtain ⟨b,h⟩ := isCompact_univ.bddAbove_image (continuous_pull (G := G) A x).norm.continuousOn
  apply (U.integrable_R.mul_const b).mono'
    (U.integrable_R.aestronglyMeasurable.smul
      (((continuous_pull A x).comp Z.continuous_g.inv).aestronglyMeasurable))
  refine .of_forall fun z => ?_
  have hz := mul_nonneg z.R_pos.le (U.nonneg z)
  change ‖(z.R * U z) • pull z.g⁻¹ A x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg hz]
  exact mul_le_mul_of_nonneg_left (h ⟨_, trivial, rfl⟩) hz

def val (U : Profile G) (A : Form) : Form :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ∫ z, (z.R * U z) • pull z.g⁻¹ A x ∂kappa G
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_pull ..) (integrable_pull ..)
      map_smul' := fun c x => by
        simp only [map_smul, smul_comm _ c, integral_smul, RingHom.id_apply] }

lemma val_apply (U : Profile G) (A : Form) (x : V) :
    val U A x = ∫ z, (z.R * U z) • pull z.g⁻¹ A x ∂kappa G := rfl

def avg (U : Profile G) : Form →ₗ[ℝ] Form where
  toFun := val U
  map_add' A B := by
    apply ContinuousLinearMap.ext; intro x
    have h (g : G) : pull g (A+B) x = pull g A x + pull g B x := by
      simp [pull_apply, add_mul]
    simp only [add_apply, val_apply, h, smul_add]
    exact integral_add (integrable_pull ..) (integrable_pull ..)
  map_smul' c A := by
    apply ContinuousLinearMap.ext; intro x
    have h (g : G) : pull g (c • A) x = c • pull g A x := by simp [pull_apply]
    simp only [smul_apply, val_apply, h, smul_comm _ c, integral_smul, RingHom.id_apply]

lemma eval_avg (U : Profile G) (A : Form) (g : G) :
    eval g (avg U A) = ∫ z, z.R * U z * eval (z.g⁻¹ * g) A ∂kappa G := by
  refine ((pair g).integral_comp_comm (integrable_pull U A (point g))).symm.trans ?_
  simp only [map_smul, ← eval_apply, eval_pull, smul_eq_mul]

/-- Sufficient support constraint on bump. -/
def narrow (G : QGroup) : Set (Z G) := {z | ‖point z.g⁻¹ - 1‖ ≤ 1/100}

lemma narrow_mem : narrow G ∈ 𝓝 (1 : Z G) := by
  have hc : Continuous (fun z : Z G => ‖point z.g⁻¹ - 1‖) := by fun_prop
  refine (hc.continuousAt (x := 1)) (Iic_mem_nhds (show ‖point (1 : Z G).g⁻¹ - 1‖ < 1/100 from ?_))
  simp only [Z.g_one, inv_one, show point (1 : G) = 1 from rfl, sub_self, norm_zero]
  norm_num

variable {U : Profile G} (hm : U.comass = 1) (hs : U.support ⊆ narrow G)
include hm hs

lemma avg_sub_bound (A : Form) : ‖avg U A - A‖ ≤ (1/50) * ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [sub_apply]
  change ‖val U A x - A x‖ ≤ _
  have hx : (∫ z, (z.R * U z) • A x ∂kappa G) = A x := by
    rw [integral_smul_const, ← Profile.comass, hm, one_smul]
  let c := 1/50 * ‖A‖ * ‖x‖
  have hc : (∫ z, z.R * U z * c ∂kappa G) = 1/50 * ‖A‖ * ‖x‖ := by
    rw [integral_mul_const, ← Profile.comass, hm, one_mul]
  rw [val_apply, ← hx, ← integral_sub (integrable_pull ..) (U.integrable_R.smul_const _), ← hc]
  apply norm_integral_le_of_norm_le (U.integrable_R.mul_const _)
  refine .of_forall fun z => ?_
  by_cases hz : U z = 0
  · simp [hz]
  have hu := mul_nonneg z.R_pos.le (U.nonneg z)
  have hg : ‖point z.g⁻¹ - 1‖ ≤ 1/100 := hs hz
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hu, ← sub_apply]
  apply mul_le_mul_of_nonneg_left _ hu
  exact ((pull z.g⁻¹ A - A).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right ((pull_bound ..).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A))) (norm_nonneg x))

lemma surj_avg : Function.Surjective (avg U) := by
  apply LinearMap.surjective_of_injective
  apply (injective_iff_map_eq_zero _).mpr
  intro A hA
  have h := avg_sub_bound hm hs A
  rw [hA, zero_sub, norm_neg A] at h
  apply (norm_eq_zero (a := A)).mp
  linarith! [norm_nonneg A]

def angular (q r : ℍ) (g : G) : ℝ := lin q (point g) * lin r (point g)

omit hm hs in
lemma angular_range {q r : ℍ} (hq : ‖q‖ ≤ 1/8) (hr : ‖r‖ ≤ 1/8) (g : G) :
    angular q r g ∈ Icc (1/4) 4 := by
  refine ⟨?_, ?_⟩
  · rw [show (1/4 : ℝ) = 1/2 * (1/2) by norm_num]
    exact mul_le_mul (half_le_lin hq _) (half_le_lin hr _) (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 1/2).trans (half_le_lin hq _))
  · rw [angular, ← eval_form]
    linarith [abs_le.mp (abs_eval_le g (form q r)), norm_form hq hr]

/-- A bounded nonnegative deconvolution. -/
theorem pos_preimage {q r : ℍ} (hq : ‖q‖ ≤ 1/8) (hr : ‖r‖ ≤ 1/8) :
    ∃ f : G → ℝ, Continuous f ∧ (∀ g, f g ∈ Icc 0 5) ∧
      ∀ g, ∫ z, z.R * U z * f (z.g⁻¹ * g) ∂kappa G = angular q r g := by
  obtain ⟨A,hA⟩ := surj_avg hm hs (form q r)
  have he := avg_sub_bound hm hs A
  rw [hA] at he
  have hb : ‖form q r - A‖ ≤ 1/8 := by
    have ht := norm_sub_le (form q r) (form q r - A)
    rw [sub_sub_cancel] at ht
    linarith! [norm_form hq hr]
  refine ⟨_, continuous_eval A, fun g => ?_, fun g => ?_⟩
  · have h := abs_le.mp (abs_eval_le g (form q r - A))
    rw [map_sub, eval_form, ← angular] at h
    obtain ⟨hl,hu⟩ := angular_range hq hr g
    constructor <;> linarith
  · rw [← eval_avg, hA, eval_form]; rfl

end Deconvolve
end OAI.NumberTheory.BSD.RADCOM.C09.Energy

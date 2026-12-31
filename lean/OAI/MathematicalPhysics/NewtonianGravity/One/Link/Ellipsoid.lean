module

public import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import OAI.MathematicalPhysics.NewtonianGravity.Space
public import OAI.MathematicalPhysics.NewtonianGravity.One.Link.Reach
import OAI.MathematicalPhysics.NewtonianGravity.Jacobian

/-!
# Matching by compact ellipsoids

Geometry of ellipsoids and a finite-impulse construction
for completely controllable linear systems.

## Source ellipsoids

Elementary geometry of the matched ellipsoids for Paper I §L.
A source is Euclidean with a surjection to shape × control.
The gauge of the latter pair is its minimal lift norm. Especially,
two incident edges using the same source and seeing exactly the same
shape map have the same shape marginal model; all that's needed to
identify their ellipsoids is a scalar stretch about the conditional
center.

Also includes the Gram right inverse control used to build the sources
in the first place.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link

open Set Function MeasureTheory
open scoped RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed

section Least
variable {E F : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Unwrapped adjoint, for performance. -/
abbrev dag (A : E →L[ℝ] F) : F →L[ℝ] E := A.adjoint

/-- Gram operator on the *target*. -/
def gram (A : E →L[ℝ] F) := A ∘L dag A

/-- Right inverse for a surjection. -/
def sectionMap (A : E →L[ℝ] F) := dag A ∘L (gram A).inverse

theorem gram_invertible [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {A : E →L[ℝ] F} (h : Surjective A) : (gram A).IsInvertible := by
  have hs : Surjective (gram A).toLinearMap := by
    rw [← LinearMap.range_eq_top, gram, ContinuousLinearMap.toLinearMap_comp,
      ← ContinuousLinearMap.adjoint_toLinearMap,
      LinearMap.range_self_comp_adjoint, LinearMap.range_eq_top]
    exact h
  exact ⟨(LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.mpr hs,
    hs⟩).toContinuousLinearEquiv, rfl⟩

/-- The range of the right inverse is orthogonal to the kernel. -/
theorem section_orth {A : E →L[ℝ] F} (x : F) {y : E} (hy : A y = 0) :
    ⟪sectionMap A x, y⟫ = 0 := by
  unfold sectionMap
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, hy,
    inner_zero_right]

omit [CompleteSpace E] in
private theorem shorter {x y : E} (hxy : ⟪x, y - x⟫ = 0) : ‖x‖ ≤ ‖y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  calc
    ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y - x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    _ = ‖x + (y - x)‖ ^ 2 := by rw [norm_add_sq_real, hxy, mul_zero, add_zero]
    _ = ‖y‖ ^ 2 := by rw [add_sub_cancel]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {A : E →L[ℝ] F} (h : Surjective A)
include h

theorem apply_section (x : F) : A (sectionMap A x) = x :=
  ((gram_invertible h).inverse_apply_eq.mp rfl).symm

theorem section_shortest {x : F} {y : E} (hy : A y = x) :
    ‖sectionMap A x‖ ≤ ‖y‖ :=
  shorter (section_orth x (by rw [map_sub, apply_section h, hy, sub_self]))

/-- Pullback metric by this right inverse is the inverse of `gram`. -/
theorem section_gram :
    dag (sectionMap A) ∘L sectionMap A = (gram A).inverse := by
  refine ContinuousLinearMap.ext fun x => ext_inner_right ℝ fun y => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  change ⟪dag A ((gram A).inverse x), sectionMap A y⟫ = _
  rw [ContinuousLinearMap.adjoint_inner_left, apply_section h]

end Least

/-- A linear map from a Euclidean source to shape × control.
Its unit ball image (for a surjective map) is the ellipsoid of interest. -/
structure Ell (H X : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] where
  map : H →L[ℝ] X × ℝ
  deriving Inhabited

namespace Ell

variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable (s : Ell H X)

def shape : H →L[ℝ] X := ContinuousLinearMap.fst ℝ X ℝ ∘L s.map
def control : H →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ X ℝ ∘L s.map

theorem surjective_shape {s : Ell H X} (h : Surjective s.map) : Surjective s.shape := by
  intro x
  obtain ⟨z, hz⟩ := h (x, 0)
  exact ⟨z, congrArg Prod.fst hz⟩

variable [CompleteSpace H] [CompleteSpace X]

/-- Center in the control direction, conditional on shape. -/
def mid := s.control ∘L sectionMap s.shape

/-- Direction realizing control variations. -/
def axis : H := dag s.control 1 - sectionMap s.shape (s.shape (dag s.control 1))

/-- Conditional control width scale. -/
def width := ‖s.axis‖

/-- Standardized control. -/
def standard (x : X) (u : ℝ) : ℝ := (u - s.mid x) / s.width

/-- Minimal-norm lift. -/
def lift (p : X × ℝ) : H :=
  sectionMap s.shape p.1 + (s.standard p.1 p.2 / s.width) • s.axis

/-- Ellipsoid gauge. -/
def gauge (p : X × ℝ) : ℝ := ‖s.lift p‖

theorem gauge_smul (c : ℝ) (p : X × ℝ) : s.gauge (c • p) = |c| * s.gauge p := by
  have hstd : s.standard (c • p).1 (c • p).2 = c * s.standard p.1 p.2 := by
    unfold standard
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, ← smul_sub, smul_eq_mul, mul_div_assoc]
  have hl : s.lift (c • p) = c • s.lift p := by
    unfold lift
    rw [hstd, Prod.smul_fst, map_smul, mul_div_assoc, mul_smul, smul_add]
  rw [gauge, gauge, hl, norm_smul, Real.norm_eq_abs]

theorem continuous_gauge : Continuous s.gauge := by
  unfold gauge lift standard
  refine (((sectionMap _).continuous.comp continuous_fst).add
    (Continuous.smul ?_ continuous_const)).norm
  exact ((continuous_snd.sub (s.mid.continuous.comp continuous_fst)).div_const _).div_const _

/-- The axis represents control on the kernel. -/
theorem inner_axis {y : H} (hy : s.shape y = 0) :
    ⟪s.axis, y⟫ = s.control y := by
  rw [axis, inner_sub_left, section_orth _ hy,
    ContinuousLinearMap.adjoint_inner_left, Real.inner_apply, sub_zero, one_mul]

theorem lift_orth {p : X × ℝ} {y : H} (hy : s.map y = 0) :
    ⟪s.lift p, y⟫ = 0 := by
  have hs : s.shape y = 0 := congrArg Prod.fst hy
  have hc : s.control y = 0 := congrArg Prod.snd hy
  rw [lift, inner_add_left, section_orth _ hs, real_inner_smul_left, s.inner_axis hs, hc,
    mul_zero, add_zero]

theorem gauge_nonneg (p : X × ℝ) : 0 ≤ s.gauge p := norm_nonneg _

theorem width_lower {z : H} (hz : s.map z = (0, 1)) : 1 ≤ s.width * ‖z‖ := by
  have hz1 : s.shape z = 0 := congrArg Prod.fst hz
  have hz2 : s.control z = 1 := congrArg Prod.snd hz
  rw [← hz2, ← s.inner_axis hz1]
  exact real_inner_le_norm _ _

variable {s} (h : Surjective s.map)
include h

theorem width_pos : 0 < s.width := by
  obtain ⟨z, hz⟩ := h (0, 1)
  exact pos_of_mul_pos_left (zero_lt_one.trans_le (s.width_lower hz)) (norm_nonneg _)

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ X]

theorem shape_axis : s.shape s.axis = 0 := by
  rw [axis, map_sub, apply_section (surjective_shape h), sub_self]

theorem control_axis : s.control s.axis = s.width * s.width := by
  rw [← s.inner_axis (shape_axis h), real_inner_self_eq_norm_mul_norm]; rfl

theorem map_lift (p : X × ℝ) : s.map (s.lift p) = p := by
  unfold lift
  apply Prod.ext
  · change s.shape (_ + _) = _
    rw [map_add, map_smul, shape_axis h, smul_zero, add_zero, apply_section (surjective_shape h)]
  · change s.control (_ + _) = _
    rw [map_add, map_smul, control_axis h, smul_eq_mul, ← mul_assoc,
      div_mul_cancel₀ _ (width_pos h).ne', standard, div_mul_cancel₀ _ (width_pos h).ne']
    exact add_sub_cancel (s.mid p.1) p.2

theorem gauge_sq (x : X) (u : ℝ) :
    s.gauge (x, u) ^ 2 = ‖sectionMap s.shape x‖ ^ 2 + s.standard x u ^ 2 := by
  rw [gauge, lift]
  change ‖sectionMap s.shape x + (s.standard x u / s.width) • s.axis‖ ^ 2 = _
  rw [norm_add_sq_real, real_inner_smul_right, section_orth _ (shape_axis h),
    mul_zero, mul_zero, add_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    div_pow, ← width, div_mul_cancel₀ _ (pow_ne_zero _ (width_pos h).ne')]

theorem standard_le (x : X) (u : ℝ) : |s.standard x u| ≤ s.gauge (x, u) :=
  le_of_sq_le_sq (by
    rw [gauge_sq h, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)) (s.gauge_nonneg _)

/-- Comparison with any lift. -/
theorem gauge_le {y : H} {p : X × ℝ} (hy : s.map y = p) :
    s.gauge p ≤ ‖y‖ :=
  shorter (s.lift_orth (by rw [map_sub, map_lift h, hy, sub_self]))

theorem gauge_lower (p : X × ℝ) : ‖p‖ ≤ ‖s.map‖ * s.gauge p :=
  calc
    ‖p‖ = ‖s.map (s.lift p)‖ := (congrArg _ (map_lift h p)).symm
    _ ≤ _ := s.map.le_opNorm _

/-- One-sided Lipschitz estimate, in a convenient form for perturbations. -/
theorem gauge_triangle (p q : X × ℝ) :
    s.gauge q ≤ s.gauge p + s.gauge (q - p) :=
  (gauge_le h (y := s.lift p + s.lift (q - p)) (by
    rw [map_add, map_lift h, map_lift h, add_sub_cancel])).trans (norm_add_le ..)

/-- When ellipsoids are related by post-composition, this is an exact isometry of
gauges. (It suffices that the new map is still surjective.) -/
theorem gauge_comp {s' : Ell H X} (h' : Surjective s'.map)
    {M : X × ℝ →L[ℝ] X × ℝ} (hM : Injective M)
    (he : ∀ y, s'.map y = M (s.map y)) (p : X × ℝ) :
    s'.gauge (M p) = s.gauge p :=
  le_antisymm
    (gauge_le h' (y := s.lift p) (by rw [he, map_lift h]))
    (gauge_le h (y := s'.lift (M p)) (hM (by rw [← he, map_lift h'])))

end Ell

namespace Ell

section
variable {H X : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Express the induced norm using an operator on `X` itself. -/
private theorem model (f : X →ₗ[ℝ] H) (h : Injective f) :
    ∃ R : X →L[ℝ] X, (∀ x, ‖f x‖ = ‖R x‖) ∧ |R.det| = f.normDet := by
  obtain ⟨b⟩ := (f.normDet_ne_zero_tfae.out 5 4).mp h
  let i : f.range →ₗᵢ[ℝ] X :=
    (b.equiv (stdOrthonormalBasis ℝ X) (Equiv.refl _)).toLinearIsometry
  refine ⟨(i.toLinearMap ∘ₗ f.rangeRestrict).toContinuousLinearMap,
    fun x => (i.norm_map (f.rangeRestrict x)).symm, ?_⟩
  change |LinearMap.det (i.toLinearMap ∘ₗ f.rangeRestrict)| = _
  rw [← LinearMap.normDet_eq_abs_det,
    LinearMap.normDet_comp_of_finrank_eq _ _ (LinearMap.finrank_range_of_inj h).symm,
    i.normDet_eq_one, one_mul]
  exact LinearMap.normDet_codRestrict _

variable [CompleteSpace H] [CompleteSpace X]

/-- Volume factor on the shape space alone. -/
def shapeFactor (A : H →L[ℝ] X) : ℝ :=
  ((sectionMap A).toLinearMap.normDet)⁻¹

/-- Volume factor on the product. -/
def factor (s : Ell H X) : ℝ :=
  s.width * shapeFactor s.shape

variable [FiniteDimensional ℝ H] {A : H →L[ℝ] X}

theorem section_injective (h : Surjective A) : Injective (sectionMap A) :=
  LeftInverse.injective (apply_section h)

theorem shapeFactor_pos (h : Surjective A) : 0 < shapeFactor A :=
  let f := (sectionMap A).toLinearMap
  inv_pos.mpr (f.normDet_nonneg.lt_of_ne'
    ((f.normDet_ne_zero_tfae.out 5 1).mp (section_injective h)))

theorem factor_pos {s : Ell H X} (h : Surjective s.map) : 0 < s.factor :=
  mul_pos (width_pos h) (shapeFactor_pos (surjective_shape h))

/-- Computation formula in terms of the inverse matrix. Useful when the
condition number is moderate. -/
theorem shapeFactor_formula (h : Surjective A) :
    shapeFactor A = (Real.sqrt ((gram A).inverse.det))⁻¹ := by
  rw [← section_gram h, ← ContinuousLinearMap.normDet_sq, RCLike.ofReal_real_eq_id, id_eq,
    Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  rfl
end

section Volume
open MeasureTheory
open scoped Pointwise ENNReal

/-- Standard model ellipsoid in product coordinates. -/
def modelBall (X : Type) [NormedAddCommGroup X] : Set (X × ℝ) :=
  {p | ‖p.1‖ ^ 2 + p.2 ^ 2 < 1}

def modelMass (X : Type) [NormedAddCommGroup X] [MeasureSpace X] : ℝ :=
  volume.real (modelBall X)

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]

omit [BorelSpace X] in
theorem modelBall_finite : volume (modelBall X) ≠ ∞ := by
  refine (lt_of_le_of_lt (measure_mono ?_) (measure_closedBall_lt_top (x := 0) (r := 1))).ne
  intro p hp
  change ‖p.1‖ ^ 2 + p.2 ^ 2 < 1 at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  apply max_le
  · exact le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (hp.le.trans_eq (one_pow 2).symm))
      zero_le_one
  · rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs, one_pow]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hp.le

omit [BorelSpace X] in
theorem modelMass_pos : 0 < modelMass X := by
  refine ENNReal.toReal_pos ?_ modelBall_finite
  have ho : IsOpen (modelBall X) := isOpen_lt
    ((continuous_fst.norm.pow 2).add (continuous_snd.pow 2)) continuous_const
  exact (ho.measure_pos volume ⟨(0, 0), by simp [modelBall]⟩).ne'

variable [CompleteSpace X] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [CompleteSpace H]
  {s : Ell H X} (h : Surjective s.map)
include h

theorem volume_unit :
    volume {p | s.gauge p < 1} = ENNReal.ofReal (s.factor * modelMass X) := by
  obtain ⟨R, hR, hdet⟩ :=
    model _ (section_injective (surjective_shape h) :
      Injective (sectionMap s.shape).toLinearMap)
  let T : X × ℝ →L[ℝ] X × ℝ :=
    (R ∘L ContinuousLinearMap.fst ℝ X ℝ).prod
      (s.width⁻¹ • (ContinuousLinearMap.snd ℝ X ℝ -
        s.mid ∘L ContinuousLinearMap.fst ℝ X ℝ))
  let B := s.width⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have low (u : ℝ) : (T (0, u)).2 = B u := by
    change s.width⁻¹ * (u - s.mid 0) = s.width⁻¹ * u
    rw [map_zero, sub_zero]
  have hT : |T.det| = s.factor⁻¹ := by
    rw [← jac_eq_abs_det T,
      jac_lower_triangular rfl T R B (fun _ => rfl) low,
      jac_eq_abs_det R, hdet]
    rw [jac_smul, jac_id, abs_inv, abs_of_pos (width_pos h), Module.finrank_self,
      pow_one, mul_one, factor, shapeFactor, mul_inv_rev, inv_inv]
  have hn : T.det ≠ 0 := abs_pos.mp (hT.symm ▸ inv_pos.mpr (factor_pos h))
  have he : {p | s.gauge p < 1} = T ⁻¹' modelBall X := by
    ext ⟨x, u⟩
    change s.gauge (x, u) < 1 ↔ ‖R x‖ ^ 2 + (s.width⁻¹ * (u - s.mid x)) ^ 2 < 1
    rw [← sq_lt_sq₀ (s.gauge_nonneg _) zero_le_one, one_pow, gauge_sq h, standard,
      div_eq_inv_mul, ← hR]
    rfl
  rw [he, Measure.addHaar_preimage_continuousLinearMap volume hn, abs_inv,
    ENNReal.ofReal_mul (factor_pos h).le, modelMass, measureReal_def,
    ENNReal.ofReal_toReal modelBall_finite]
  change ENNReal.ofReal |T.det|⁻¹ * _ = _
  rw [hT, inv_inv]

theorem volume_ball (r : ℝ) (hr : 0 < r) :
    volume {p | s.gauge p < r} =
      ENNReal.ofReal (r ^ Module.finrank ℝ (X × ℝ) * (s.factor * modelMass X)) := by
  have he : {p | s.gauge p < r} = r • {p | s.gauge p < 1} := by
    ext p
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_ofPred, mem_ofPred, gauge_smul, abs_inv,
      abs_of_pos hr, inv_mul_lt_iff₀ hr, mul_one]
  rw [he, Measure.addHaar_smul_of_nonneg volume hr.le, volume_unit h,
    ENNReal.ofReal_mul (pow_nonneg hr.le _)]

theorem factor_comp {s' : Ell H X} (h' : Surjective s'.map)
    {M : X × ℝ →L[ℝ] X × ℝ} (hM : Bijective M)
    (he : ∀ y, s'.map y = M (s.map y)) :
    s'.factor = |M.det| * s.factor := by
  have him : {p | s'.gauge p < 1} = M '' {p | s.gauge p < 1} := by
    ext p
    constructor
    · obtain ⟨q, rfl⟩ := hM.surjective p
      rw [mem_ofPred, gauge_comp h h' hM.injective he]
      exact fun hq => ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [mem_ofPred, gauge_comp h h' hM.injective he]
      exact hq
  have hs := factor_pos h
  have hs' := factor_pos h'
  have hm : 0 < modelMass X := modelMass_pos
  apply mul_right_cancel₀ hm.ne'
  rw [mul_assoc]
  apply (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg hs'.le hm.le)
      (mul_nonneg (abs_nonneg _) (mul_nonneg hs.le hm.le))).mp
  rw [ENNReal.ofReal_mul (abs_nonneg _), ← volume_unit h, ← volume_unit h',
    him, ← jac_eq_abs_det M, volume_image_linear le_rfl]

end Volume

end Ell
end OAI.MathematicalPhysics.NewtonianGravity.One.Link

/-!
## A finite impulse response construction

Paper I §§B, ZA: a linear-control lemma behind matching.

Given a sequence of invertible linear steps on shape + scalar control,
we ask to match across each step two full-dimensional source models.
Across *junctions* of successive steps we only need shape agreement.

The FIR itself does not need step invertibility. Assume reachability,
using arbitrary scalar controls at each step, on windows of length h.

* Place a pulse with prescribed pair at the middle step of each
  window of length 2h+1. Continue to either side by h-step bridges
  to/from zero shape (using the Gram right inverse).
* Sum them. Use a source independent row for each window start
  residue. At each step the pulse centered there uses a different
  row from all other pulses hitting that step.
* Thus projection on departure pair is surjective, while shape
  matches exactly at every junction.

Different from the Gaussian version: we keep the common source,
to describe compact ellipsoids, rather than just the covariance data.

All linear algebra and windows have size depending only on h. In
particular we do not solve an infinite recursion to obtain matching
shapes. This matters for computational prediction.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.One.Link.FIR

open ContinuousLinearMap Function
open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

section Route

variable (h : ℕ) (m : ℕ → Transfer X)

/-- Control reading; the vector gives inputs up to the horizon. -/
def feed (n : ℕ) : V h →L[ℝ] ℝ :=
  if h' : n < h then EuclideanSpace.proj ⟨n, h'⟩ else 0

/-- Shape after n steps. -/
def evolve : ℕ → (X × V h →L[ℝ] X)
  | 0 => fst ℝ X (V h)
  | n+1 =>
    fst ℝ X ℝ ∘L m n ∘L
      (evolve n).prod (feed h n ∘L snd ℝ X (V h))

theorem evolve_step (x : X) (u : V h) (n : ℕ) :
    evolve h m (n+1) (x, u) = (m n (evolve h m n (x, u), feed h n u)).1 := by
  rw [evolve]
  rfl

/-- Reach response. -/
def response := evolve h m h ∘L inr ℝ X (V h)

variable {h m}

private theorem respond {B : ℝ} (hr : Reach B h m) (x : X) :
    ∃ v : Fin h → ℝ, response h m (WithLp.toLp 2 v) = x ∧ ∀ i, ‖v i‖ ≤ B * ‖x‖ := by
  obtain ⟨y, u, h₀, hh, hu⟩ := hr x
  let v := WithLp.toLp 2 (fun i : Fin h => u i)
  have go (i) (hi : i ≤ h) : evolve h m i (0, v) = y i := by
    induction i with
    | zero => rw [evolve, h₀]; rfl
    | succ i ih =>
      rw [evolve_step, ih (Nat.le_of_succ_le hi), feed, dite_eq_left (show i < h from hi)]
      exact (hu i hi).1
  exact ⟨fun i => u i, (go h le_rfl).trans hh, fun i => (hu i i.isLt).2⟩

theorem surjective {B : ℝ} (hr : Reach B h m) : Surjective (response h m) := by
  intro x
  obtain ⟨_, he, _⟩ := respond hr x
  exact ⟨_, he⟩

/-- Cost to convert input norms. -/
def cost (h : ℕ) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin h) ℝ).symm.toContinuousLinearMap‖

variable [CompleteSpace X]

theorem norm_section [FiniteDimensional ℝ X] {B : ℝ} (hr : Reach B h m) (hB : 0 ≤ B) :
    ‖sectionMap (response h m)‖ ≤ cost h * B := by
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg _) hB) fun x => ?_
  obtain ⟨v, he, hv⟩ := respond hr x
  refine (section_shortest (surjective hr) he).trans ?_
  rw [mul_assoc]
  refine ((EuclideanSpace.equiv (Fin h) ℝ).symm.toContinuousLinearMap.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg _))).mpr hv

variable (h m)

/-- Data for bridge from x to y in h steps. -/
def controls (x y : X × ℝ →L[ℝ] X) :=
  sectionMap (response h m) ∘L (y - evolve h m h ∘L inl ℝ X (V h) ∘L x)

/-- Bridge pair at step n. -/
def bridge (x y : X × ℝ →L[ℝ] X) (n : ℕ) : Transfer X :=
  let u := controls h m x y
  (evolve h m n ∘L x.prod u).prod (feed h n ∘L u)

variable (x y : X × ℝ →L[ℝ] X)

theorem bridge_zero (p) : (bridge h m x y 0 p).1 = x p := by
  unfold bridge
  rw [evolve]
  rfl

theorem bridge_step (p) (n) :
    (m n (bridge h m x y n p)).1 = (bridge h m x y (n+1) p).1 :=
  (evolve_step ..).symm

theorem bridge_end [FiniteDimensional ℝ X]
    (hr : Surjective (response h m)) (p) :
    (bridge h m x y h p).1 = y p := by
  let u := controls h m x y p
  have jump : evolve h m h (0, u) = y p - evolve h m h (x p, 0) :=
    apply_section hr _
  change evolve h m h (x p, u) = _
  rw [show (x p, u) = (x p, 0) + (0, u) by rw [Prod.mk_add_mk, add_zero, zero_add],
    map_add, jump, add_sub_cancel]

end Route

variable [CompleteSpace X]
section Band

variable (h : ℕ) (M : ℤ → Transfer X)

def fromAt (M : ℤ → Transfer X) (i : ℤ) (j : ℕ) := M (i+j)

/-- Pulse from window starting at i, evaluated j steps later.
Its center value (at j=h) is the prescribed pair. -/
def pulse (i : ℤ) (j : ℕ) : Transfer X :=
  if j < h then bridge h (fromAt M i) 0 (fst ℝ X ℝ) j
  else if j = h then .id ℝ _
  else bridge h (fromAt M (i+h+1)) (fst ℝ X ℝ ∘L M (i+h)) 0 (j - (h+1))

theorem pulse_center (i) (p) : pulse h M i h p = p := by
  rw [pulse, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  rfl

theorem pulse_start (hh : 0 < h) (i) (p) : (pulse h M i 0 p).1 = 0 := by
  rw [pulse, ite_eq_left hh, bridge_zero]
  rfl

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  (seed : ℤ → H →L[ℝ] X × ℝ)

/-- Superposition from windows containing k. -/
def band (k : ℤ) : H →L[ℝ] X × ℝ :=
  ∑ j ∈ Finset.range (2*h+1), pulse h M (k-j) j ∘L seed (k-j)

theorem band_apply (k : ℤ) (z : H) :
    band h M seed k z =
      ∑ j ∈ Finset.range (2*h+1), pulse h M (k-j) j (seed (k-j) z) :=
  sum_apply ..

variable [FiniteDimensional ℝ X]
  (hM : ∀ i, Surjective (response h (fromAt M i)))
include hM

theorem pulse_end (i) (p) : (pulse h M i (2*h+1) p).1 = 0 := by
  have h' : h < 2*h+1 := by omega
  rw [pulse, ite_eq_right h'.not_gt, ite_eq_right h'.ne',
    show 2*h+1 - (h+1) = h by omega, bridge_end _ _ _ _ (hM _)]
  rfl

theorem pulse_step (i) (j : ℕ) (p) :
    (M (i+j) (pulse h M i j p)).1 = (pulse h M i (j+1) p).1 := by
  rcases lt_trichotomy j h with lt | eq | gt
  · rw [pulse, ite_eq_left lt]
    refine (bridge_step h (fromAt M i) _ _ p j).trans ?_
    rcases (show j+1 ≤ h from lt).lt_or_eq with lt' | eq
    · rw [pulse, ite_eq_left lt']
    · rw [eq, pulse_center, bridge_end _ _ _ _ (hM _)]
      rfl
  · subst j
    have h' := Nat.lt_succ_self h
    rw [pulse_center, pulse, ite_eq_right h'.not_gt, ite_eq_right h'.ne', Nat.sub_self, bridge_zero]
    rfl
  · have h' := Nat.lt_succ_of_lt gt
    rw [pulse, ite_eq_right gt.not_gt, ite_eq_right gt.ne', pulse, ite_eq_right h'.not_gt,
      ite_eq_right h'.ne',
      show j + 1 - (h+1) = j - (h+1) + 1 by omega, ← bridge_step]
    congr 2
    unfold fromAt
    congr 1
    omega

omit hM in
private theorem seam {A : Type} [AddCommMonoid A] (n : ℕ) (f g : ℕ → A)
    (h : ∀ i, f i = g (i+1)) (h₀ : g 0 = 0) (hn : g n = 0) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range n, g i := by
  have e := Finset.sum_range_succ' g n
  rw [Finset.sum_range_succ, hn, h₀, add_zero, add_zero] at e
  exact (Finset.sum_congr rfl (fun i _ => h i)).trans e.symm

theorem band_step (hh : 0 < h) (k : ℤ) (z : H) :
    (M k (band h M seed k z)).1 = (band h M seed (k+1) z).1 := by
  rw [band_apply, map_sum, Prod.fst_sum, band_apply, Prod.fst_sum]
  refine seam _ _ _ (fun j => ?_) (pulse_start h M hh _ _) (pulse_end h M hM _ _)
  rw [show k+1 - (↑(j+1):ℤ) = k-j by omega,
    ← pulse_step h M hM, sub_add_cancel]

end Band

section Seeds

/-- Window slot. -/
def slot (h : ℕ) (i : ℤ) : Fin (2*h+1) :=
  let hp : (0:ℤ) < (↑(2*h+1):ℤ) := by omega
  ⟨(i % (↑(2*h+1):ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg i hp.ne')).mpr (Int.emod_lt_of_pos i hp)⟩

theorem slot_val (h : ℕ) (i : ℤ) :
    ((slot h i).val : ℤ) = i % (↑(2*h+1):ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (by omega))

theorem slot_inj (h : ℕ) (k : ℤ) {i j : ℕ} (hi : i < 2*h+1) (hj : j < 2*h+1)
    (e : slot h (k-i) = slot h (k-j)) : i = j := by
  have he : k-i ≡ k-j [ZMOD (↑(2*h+1):ℤ)] := by
    rw [Int.ModEq, ← slot_val, ← slot_val, e]
  have he := he.sub_left k
  rw [sub_sub_cancel, sub_sub_cancel, Int.ModEq,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hi),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hj)] at he
  exact Int.ofNat_inj.mp he

variable (h : ℕ)

/-- Place independent slot seeds, scaled by the local width at the middle step. -/
def seeds {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : ℤ → ℝ) (row : Fin (2*h+1) → H →L[ℝ] X × ℝ) (i : ℤ) :=
  w (i+h) • row (slot h i)

theorem band_spike {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (M : ℤ → Transfer X) (w : ℤ → ℝ) (row : Fin (2*h+1) → H →L[ℝ] X × ℝ)
    (k : ℤ) (z : H)
    (hr : ∀ j, j ≠ slot h (k-h) → row j z = 0) :
    band h M (seeds h w row) k z = w k • row (slot h (k-h)) z := by
  have hh : h < 2*h+1 := by omega
  rw [band_apply, Finset.sum_eq_single_of_mem h (Finset.mem_range.mpr hh),
    pulse_center, seeds, sub_add_cancel, smul_apply]
  intro j hj ne
  rw [seeds, smul_apply, hr _ (fun e => ne (slot_inj h k (Finset.mem_range.mp hj) hh e)),
    smul_zero, map_zero]

end Seeds

/-! ### Source coordinates -/

/-- Slot-indexed Euclidean source. -/
abbrev Source (ι : Type) (h : ℕ) :=
  EuclideanSpace ℝ (Fin (2*h+1) × Option ι)

variable {ι : Type} [Fintype ι] {h : ℕ}

local notation "RowSpace" => EuclideanSpace ℝ ι

/-- Projection reading a pair. -/
def row (r : Fin (2*h+1)) : Source ι h →L[ℝ] RowSpace × ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun z := (WithLp.toLp 2 fun i => z (r, some i), z (r, none))
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

def atom (p : RowSpace × ℝ) : Option ι → ℝ
  | some i => p.1 i
  | none => p.2

/-- Put all other slots to zero. -/
def insertRow (r : Fin (2*h+1)) : RowSpace × ℝ →L[ℝ] Source ι h :=
  LinearMap.toContinuousLinearMap {
    toFun p := WithLp.toLp 2 fun j => if j.1 = r then atom p j.2 else 0
    map_add' p q := by
      ext j
      change (if j.1 = r then _ else (0:ℝ)) =
        (if j.1 = r then _ else (0:ℝ)) + (if j.1 = r then _ else (0:ℝ))
      split
      · cases j.2 <;> rfl
      · exact (add_zero _).symm
    map_smul' a p := by
      ext j
      change (if j.1 = r then _ else (0:ℝ)) = a • (if j.1 = r then _ else (0:ℝ))
      split
      · cases j.2 <;> rfl
      · exact (smul_zero _).symm }

theorem row_insert (r s : Fin (2*h+1)) (p : RowSpace × ℝ) :
    row r (insertRow s p) = if r = s then p else 0 := by
  refine Prod.ext ?_ ?_
  · ext i
    change (if r = s then p.1 i else 0) = _
    split <;> rfl
  · change (if r = s then p.2 else 0) = _
    split <;> rfl

/-- Window construction of a source model on a departure pair. -/
def source (h : ℕ) (M : ℤ → Transfer RowSpace) (w : ℤ → ℝ) (k : ℤ) :
    Ell (Source ι h) RowSpace :=
  ⟨band h M (seeds h w row) k⟩

def plant (h : ℕ) (k : ℤ) : RowSpace × ℝ →L[ℝ] Source ι h :=
  insertRow (slot h (k-h))

theorem source_plant (h : ℕ) (M : ℤ → Transfer RowSpace) (w : ℤ → ℝ) (k : ℤ)
    (p : RowSpace × ℝ) :
    (source h M w k).map (plant h k p) = w k • p := by
  change band h M (seeds h w row) k _ = _
  rw [plant, band_spike, row_insert, ite_eq_left rfl]
  intro j hj
  rw [row_insert, ite_eq_right hj]

end OAI.MathematicalPhysics.NewtonianGravity.One.Link.FIR

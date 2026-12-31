module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroVolume
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcAxes
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Coordinate pairings and dual variables

Volume transport; API for the coordinate dot product, transposes and plane waves.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open scoped Accelerate FastAdditive
open MeasureTheory

variable {E F ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι] [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F κ] [Fintype κ]

section
variable (E) [MeasureSpace E] [BorelSpace E] [IsAxesVolume E]

theorem Axes.volume_repr_symm : MeasurePreserving ((Axes.repr E).symm) :=
  MeasurePreserving.symm (e := (Axes.repr E).toHomeomorph.toMeasurableEquiv) (Axes.volume_mp E)

include ι in
theorem IsAxesVolume.haar : Measure.IsAddHaarMeasure (volume (α := E)) := by
  rw [← (Axes.volume_repr_symm E).map_eq]
  exact (Axes.repr E).symm.isAddHaarMeasure_map volume

end

namespace Axes

variable (E) in
/-- Coordinate dot product as a continuous bilinear form. -/
def dotL : E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ i : ι, (coord i).smulRight (coord i)

theorem dotL_apply (x y : E) : dotL E x y = dot x y := by simp [dotL, dot]

@[simp] theorem zero_dot (z : E) : dot 0 z = 0 := by simp [← dotL_apply]

@[simp] theorem neg_dot (x z : E) : dot (-x) z = -dot x z := by simp [← dotL_apply]

theorem add_dot (x y z : E) : dot (x + y) z = dot x z + dot y z := by simp [← dotL_apply]

theorem sub_dot (x y z : E) : dot (x - y) z = dot x z - dot y z := by simp [← dotL_apply]

theorem smul_dot (r : ℝ) (x z : E) : dot (r • x) z = r * dot x z := by simp [← dotL_apply]

theorem sum_dot {α : Type*} (s : Finset α) (f : α → E) (z : E) :
    dot (∑ i ∈ s, f i) z = ∑ i ∈ s, dot (f i) z := by
  simp [← dotL_apply]

@[simp] theorem dot_zero (z : E) : dot z 0 = 0 := by simp [← dotL_apply]

@[simp] theorem dot_neg (z x : E) : dot z (-x) = -dot z x := by simp [← dotL_apply]

theorem dot_add (z x y : E) : dot z (x + y) = dot z x + dot z y := by simp [← dotL_apply]

theorem dot_sub (z x y : E) : dot z (x - y) = dot z x - dot z y := by simp [← dotL_apply]

theorem dot_smul (z : E) (r : ℝ) (x : E) : dot z (r • x) = r * dot z x := by simp [← dotL_apply]

theorem dot_sum (z : E) {α : Type*} (s : Finset α) (f : α → E) :
    dot z (∑ i ∈ s, f i) = ∑ i ∈ s, dot z (f i) := by
  simp [← dotL_apply]

theorem dot_comm (x y : E) : dot x y = dot y x := by simp [dot, mul_comm]

@[simp] theorem axis_dot (i : ι) (x : E) : dot (axis E i) x = coord i x := by
  classical
  simp [dot]

@[simp] theorem dot_axis (x : E) (i : ι) : dot x (axis E i) = coord i x := by
  rw [dot_comm, axis_dot]

theorem dot_ext {x y : E} (h : ∀ z, dot x z = dot y z) : x = y :=
  Axes.ext fun i => by simpa using h (axis E i)

theorem dot_prod (x y : E × F) : dot x y = dot x.1 y.1 + dot x.2 y.2 := by
  simp [dot, Fintype.sum_sum_type]

theorem dot_pi [DecidableEq ι] (x y : ι → ℝ) : dot x y = x ⬝ᵥ y := rfl

@[simp] theorem dot_real (x y : ℝ) : dot x y = x * y := by simp [dot]

theorem tr_dot (A : E →L[ℝ] F) (ξ : F) (x : E) : dot (tr A ξ) x = dot ξ (A x) := by
  conv_rhs => rw [← expansion x]
  simp only [tr, show vec = axis E from rfl, map_sum, map_smul, sum_dot, dot_sum, smul_dot,
    axis_dot, dot_smul]
  simp only [mul_comm]

@[simp] theorem coord_tr (A : E →L[ℝ] F) (ξ : F) (i : ι) :
    coord i (tr A ξ) = dot ξ (A (axis E i)) := by rw [← dot_axis, tr_dot]

theorem tr_comp {G η : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Axes G η] [Fintype η] (B : F →L[ℝ] G) (A : E →L[ℝ] F) (ξ : G) :
    tr (B.comp A) ξ = tr A (tr B ξ) :=
  dot_ext fun z => by simp [tr_dot]

@[simp] theorem tr_id (ξ : E) : tr (.id ℝ E) ξ = ξ :=
  dot_ext fun z => by simp [tr_dot]

variable (E F) in
/-- Coordinate transposition as a bilinear map; smooth in both the map and the covector. -/
def trL : (E →L[ℝ] F) →L[ℝ] F →L[ℝ] E :=
  ∑ i : ι, ((ContinuousLinearMap.smulRightL ℝ F E).flip (axis E i)).comp
    ((dotL F).flip.comp (ContinuousLinearMap.apply ℝ F (axis E i)))

theorem trL_apply (A : E →L[ℝ] F) (ξ : F) : trL E F A ξ = tr A ξ := by
  simp [trL, tr, dotL_apply, axis]

@[simp] theorem norm_wave (ξ x : E) : ‖wave ξ x‖ = 1 := by
  rw [wave, mul_comm, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem wave_ne_zero (ξ x : E) : wave ξ x ≠ 0 := Complex.exp_ne_zero _

theorem wave_comm (ξ x : E) : wave ξ x = wave x ξ := by rw [wave, wave, dot_comm]

theorem wave_prod (ξ x : E × F) : wave ξ x = wave ξ.1 x.1 * wave ξ.2 x.2 := by
  rw [wave, dot_prod, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

@[simp] theorem wave_zero (ξ : E) : wave ξ 0 = 1 := by simp [wave]

@[simp] theorem zero_wave (x : E) : wave 0 x = 1 := by simp [wave]

theorem add_wave (ξ η x : E) : wave (ξ + η) x = wave ξ x * wave η x := by
  rw [wave, add_dot, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

theorem wave_add (ξ x y : E) : wave ξ (x + y) = wave ξ x * wave ξ y := by
  rw [wave, dot_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

open scoped ComplexConjugate

theorem neg_wave (ξ x : E) : wave (-ξ) x = (wave ξ x)⁻¹ := by simp [wave, Complex.exp_neg]

theorem wave_neg (ξ x : E) : wave ξ (-x) = (wave ξ x)⁻¹ := by simp [wave, Complex.exp_neg]

theorem conj_wave (ξ x : E) : conj (wave ξ x) = wave (-ξ) x := by
  simp [wave, ← Complex.exp_conj]

@[fun_prop] theorem contDiff_dot (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : E × E => dot z.1 z.2) := by
  simp only [← dotL_apply]
  fun_prop

@[fun_prop] theorem contDiff_tr (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : (E →L[ℝ] F) × F => tr z.1 z.2) := by
  simp only [← trL_apply]
  fun_prop

@[fun_prop] theorem contDiff_wave (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun z : E × E => wave z.1 z.2) := by
  unfold wave
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_dot n))).cexp

theorem pd_wave (i : ι) (ξ x : E) :
    pd i (wave ξ) x = (Complex.I * coord i ξ) * wave ξ x := by
  have h := (((Complex.ofRealCLM.comp (dotL E ξ)).hasFDerivAt (x := x)).const_mul
    Complex.I).cexp
  unfold pd wave
  simp only [← dotL_apply]
  change fderiv ℝ (fun z => Complex.exp (Complex.I *
    (Complex.ofRealCLM.comp (dotL E ξ)) z)) x _ = _
  rw [h.fderiv]
  simp [dotL_apply, mul_comm]

end Axes

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

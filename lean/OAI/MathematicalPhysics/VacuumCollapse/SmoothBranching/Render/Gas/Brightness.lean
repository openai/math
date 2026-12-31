module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.API
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Brightness, transport, and gas-stress conventions

We use physical Cartesian coordinates `x` on the cylinder, `x ≠ 0`; its first coordinate
is temporal. A spatial momentum `p ≠ 0` gives a null covector `wav`, raising to a **past**
null vector (the sign matches the Hamiltonian conventions of `Bichar`; one may send this
covector to its negative to compare with a future convention). Physical brightness on this
momentum space is homogeneous of degree −4. We represent it by a normalized angular field
`U x p`: its value on a direction is represented on the unit sphere with the extra factor
`rad x ^ 2` removed again in `phys`. We extend `U` to all momentum space by a fixed smooth
radial mask `chi^2`. Thus the `Profile` exponent is 2 for `U`, 1 for signed square roots.

`transport` is the scale-normalized Liouville operator on `U`, `stress` the normalized
stress as a **contravariant tensor density**, with both metric and field arguments
scale-normalized for the cylinder (physical metric components themselves are taken as
already scale-normalized). In particular `stress` includes the factor `rad x ^ 2` through `U`.

Compare V.C1.1.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix RealArith

open Set Filter Matrix
open scoped Topology ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Bichar MeasureTheory

def cutoff : ContDiffBump (1 : ℝ) where
  rIn := 1/8
  rOut := 1/4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def chi (r : ℝ) : ℝ := cutoff r

def outer : ContDiffBump (1 : ℝ) where
  rIn := 1/3
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def mask (r : ℝ) : ℝ := outer r

def Profile (k : ℕ) (U : V 3 → ℝ) : Prop :=
  ∀ p, U p = chi (rad p)^k * U (dir p)

/-- Return to the homogeneous brightness on physical spatial momenta. -/
def phys (U : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) : ℝ :=
  U x (dir p) / (rad x^2 * rad p^4)

/-- Length of the (weighted) log-radial integration interval. -/
def mass : ℝ := ∫ r, chi r ^ 2 / r

/-- Contravariant density integrand, before multiplying by brightness. -/
def bare (G : Mat 4 4) (p : V 3) : Mat 4 4 :=
  (-aff G p) • vecMulVec (tang G p) (tang G p)

/-- Kernel for normalized, radially masked fields; smooth also across zero. -/
def kernel (G : Mat 4 4) (p : V 3) : Mat 4 4 :=
  (mask (rad p) / (mass * rad p^4)) • bare G p

/-- Normalized stress (contravariant tensor density times squared radius). -/
def stress (G : Mat 4 4) (U : V 3 → ℝ) : Mat 4 4 :=
  ∫ p, U p • kernel G p

/-! ## Transport -/

def jet (g : Met) (x : V 4) (i : Fin 4) : Mat 4 4 := rad x • pd i g x

section

variable (G : Mat 4 4) (j : Fin 4 → Mat 4 4)

/-- Change in momentum, for the normalized transport time increment (physical slice
time increment divided by `rad x`). -/
def push (p : V 3) : V 3 := fun i =>
  aff G p / 2 * bil (j i.succ) (tang G p) (tang G p)

/-- Logarithmic rate of change of the momentum radius. -/
def gain (p : V 3) : ℝ := (p ⬝ᵥ push G j p) / rad p^2

/-- Project away the radial component in momentum space. -/
def turn (p : V 3) : V 3 := push G j p - gain G j p • p

/-- Multiplicative rate for normalized brightness to represent a transported brightness.
`θ` here is `dir x`. -/
def rate (θ : V 4) (p : V 3) : ℝ := 2 * (θ ⬝ᵥ tang G p) + 4 * gain G j p

end

def transport (g : Met) (U : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) : ℝ :=
  fderiv ℝ (Function.uncurry U) (x, p) (rad x • tang (g x) p, turn (g x) (jet g x) p) -
    rate (g x) (jet g x) (dir x) p * U x p

def liouville (g : Met) (B : V 4 → V 3 → ℝ) (x : V 4) (p : V 3) : ℝ :=
  fderiv ℝ (Function.uncurry B) (x, p) (tang (g x) p, force g x p)

/-! ## Radial masks -/

theorem contDiff_chi : ContDiff ℝ ∞ chi := cutoff.contDiff

theorem chi_support {r : ℝ} (h : chi r ≠ 0) : r ∈ Ioo (3/4) (5/4) := by
  change r ∈ Function.support ⇑cutoff at h
  rw [cutoff.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  change -(1/4) < r-1 ∧ r-1 < 1/4 at h
  constructor <;> rarith [h.1, h.2]

theorem chi_one_of_mem {r : ℝ} (h : r ∈ Icc (7/8) (9/8)) : chi r = 1 := by
  apply cutoff.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1/8) ≤ r-1 ∧ r-1 ≤ 1/8
  constructor <;> rarith [h.1, h.2]

@[simp] theorem chi_zero : chi 0 = 0 := by
  by_contra h
  rarith [(chi_support h).1]

@[simp] theorem chi_one : chi 1 = 1 := chi_one_of_mem (by constructor <;> norm_num)

theorem chi_nonneg (r : ℝ) : 0 ≤ chi r := cutoff.nonneg

theorem chi_le_one (r : ℝ) : chi r ≤ 1 := cutoff.le_one

theorem contDiff_mask : ContDiff ℝ ∞ mask := outer.contDiff

theorem mask_support {r : ℝ} (h : mask r ≠ 0) : r ∈ Ioo (1/2) (3/2) := by
  change r ∈ Function.support ⇑outer at h
  rw [outer.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
  change -(1/2) < r-1 ∧ r-1 < 1/2 at h
  constructor <;> rarith [h.1, h.2]

theorem mask_one_of_mem {r : ℝ} (h : r ∈ Icc (2/3) (4/3)) : mask r = 1 := by
  apply outer.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1/3) ≤ r-1 ∧ r-1 ≤ 1/3
  constructor <;> rarith [h.1, h.2]

@[simp] theorem mask_zero : mask 0 = 0 := by
  by_contra h
  rarith [(mask_support h).1]

@[simp] theorem mask_one : mask 1 = 1 := mask_one_of_mem (by constructor <;> norm_num)

theorem mask_nonneg (r : ℝ) : 0 ≤ mask r := outer.nonneg

theorem mask_le_one (r : ℝ) : mask r ≤ 1 := outer.le_one

theorem mask_one_of_chi {r : ℝ} (h : chi r ≠ 0) : mask r = 1 :=
  mask_one_of_mem ⟨by rarith [(chi_support h).1], by rarith [(chi_support h).2]⟩

theorem kernel_support {G : Mat 4 4} {p : V 3} (h : kernel G p ≠ 0) :
    rad p ∈ Ioo (1/2) (3/2) := by
  refine mask_support fun he => h ?_
  rw [kernel, he, zero_div, zero_smul]

theorem mass_integrand_nonneg (r : ℝ) : 0 ≤ chi r ^ 2 / r := by
  by_cases h : chi r = 0
  · simp [h]
  · exact div_nonneg (sq_nonneg _) (by rarith [(chi_support h).1])

theorem mass_integrand_support {r : ℝ} (h : chi r ^ 2 / r ≠ 0) :
    r ∈ Ioo (3/4) (5/4) :=
  chi_support fun he => h (by simp [he])

theorem mass_continuous : Continuous (fun r => chi r ^ 2 / r) := by
  rw [continuous_iff_continuousAt]
  intro r
  by_cases h : r = 0
  · subst r
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 3/4 by norm_num)] with r hr
    exact (not_ne_iff.mp fun he => hr.asymm (mass_integrand_support he).1).symm
  · exact (contDiff_chi.continuous.continuousAt.pow 2).div continuousAt_id h

theorem mass_integrable : Integrable (fun r => chi r ^ 2 / r) :=
  mass_continuous.integrable_of_hasCompactSupport <|
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ h =>
      Ioo_subset_Icc_self (mass_integrand_support h)

theorem mass_pos : 0 < mass :=
  integral_pos_of_integrable_nonneg_nonzero (x := 1)
    mass_continuous mass_integrable mass_integrand_nonneg (by simp)

theorem integral_mass : ∫ r in Ioi 0, chi r ^ 2 / r = mass :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun r hr =>
    not_ne_iff.mp fun he => hr (show 0 < r by rarith [(mass_integrand_support he).1])

theorem contDiff_chi_rad : ContDiff ℝ ∞ (fun p : V 3 => chi (rad p)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p = 0
  · subst p
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have : ∀ᶠ p : V 3 in 𝓝 0, rad p < 3/4 :=
      continuous_rad.continuousAt.eventually (gt_mem_nhds (by norm_num))
    exact this.mono fun p hp => not_ne_iff.mp fun he => hp.asymm (chi_support he).1
  · exact contDiff_chi.contDiffAt.comp p (contDiffAt_rad h)

theorem contDiff_mask_rad : ContDiff ℝ ∞ (fun p : V 3 => mask (rad p)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p = 0
  · subst p
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have : ∀ᶠ p : V 3 in 𝓝 0, rad p < 1/2 :=
      continuous_rad.continuousAt.eventually (gt_mem_nhds (by norm_num))
    exact this.mono fun p hp => not_ne_iff.mp fun he => hp.asymm (mask_support he).1
  · exact contDiff_mask.contDiffAt.comp p (contDiffAt_rad h)

/-! ## Profiles -/

namespace Profile

variable {k l : ℕ} {U W : V 3 → ℝ}

theorem mk (f : V 3 → ℝ) :
    Profile k (fun p => chi (rad p)^k * f (dir p)) := by
  intro p
  by_cases hp : p = 0
  · subst p
    cases k <;> simp
  · simp only [rad_dir hp, chi_one, one_pow, dir_dir, one_mul]

protected theorem zero : Profile k 0 := fun _ => (mul_zero _).symm

protected theorem add (h : Profile k U) (g : Profile k W) : Profile k (U + W) := by
  intro p
  rw [Pi.add_apply, Pi.add_apply, mul_add, ← h p, ← g p]

protected theorem sub (h : Profile k U) (g : Profile k W) : Profile k (U - W) := by
  intro p
  rw [Pi.sub_apply, Pi.sub_apply, mul_sub, ← h p, ← g p]

protected theorem smul (h : Profile k U) (a : ℝ) : Profile k (a • U) := by
  intro p
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h p, mul_left_comm]

protected theorem mul (h : Profile k U) (g : Profile l W) : Profile (k+l) (U * W) := by
  intro p
  rw [Pi.mul_apply, Pi.mul_apply, pow_add, h p, g p]
  rarith

theorem sq (h : Profile 1 U) : Profile 2 (U^2) := by rw [pow_two]; exact h.mul h

theorem chi_ne (h : Profile k U) (hk : k ≠ 0) {p : V 3} (hp : U p ≠ 0) : chi (rad p) ≠ 0 :=
  fun he => hp (by rw [h p, he, zero_pow hk, zero_mul])

theorem support (h : Profile k U) (hk : k ≠ 0) {p : V 3} (hp : U p ≠ 0) :
    rad p ∈ Ioo (3/4) (5/4) :=
  chi_support (h.chi_ne hk hp)

theorem apply_zero (h : Profile k U) (hk : k ≠ 0) : U 0 = 0 := by
  rw [h 0, rad_zero, chi_zero, zero_pow hk, zero_mul]

theorem mask_mul (h : Profile k U) (hk : k ≠ 0) (p : V 3) : mask (rad p) * U p = U p := by
  by_cases hp : U p = 0
  · rw [hp, mul_zero]
  · rw [mask_one_of_chi (h.chi_ne hk hp), one_mul]

theorem hasCompactSupport (h : Profile k U) (hk : k ≠ 0) : HasCompactSupport U :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (5/4)) fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_rad p).trans (h.support hk hp).2.le

theorem ext (h : Profile k U) (g : Profile k W) (hk : k ≠ 0)
    (he : ∀ p, rad p = 1 → U p = W p) : U = W := by
  funext p
  by_cases hp : p = 0
  · rw [hp, h.apply_zero hk, g.apply_zero hk]
  · rw [h p, g p, he _ (rad_dir hp)]

end Profile

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

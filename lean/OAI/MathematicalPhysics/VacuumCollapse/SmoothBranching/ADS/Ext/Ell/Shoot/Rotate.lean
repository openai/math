module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Face.Boundary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ReducedTheory
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Ax Filter Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-!
# Rotations for angular shooting

In the stationary elliptic equations at Schwarzschild we use a decomposition
by angular band. Rotations are orthogonal spatial maps. For convenience we
allow either sign on time too.

Topics:
* the rotation group, its action on space and time, convolution and
  exact interpolation;
* angular bands, the finite-dimensional trace space, and fields
  composed from them;
* rotational covariance of the operators in the equations and screen
  boundary conditions.
-/

section

abbrev M := Mat 4 4

def IsRotation (m : M) : Prop :=
  mᵀ * m = 1 ∧ (m *ᵥ dt = dt ∨ m *ᵥ dt = -dt)

def G := {m // IsRotation m}

namespace G

def mat (g : G) : M := g.1

variable (g h : G)

lemma injective_mat : Function.Injective mat := fun _ _ => Subtype.ext

lemma orth : g.matᵀ * g.mat = 1 := g.2.1

lemma dt_or : g.mat *ᵥ dt = dt ∨ g.mat *ᵥ dt = -dt := g.2.2

lemma orth' : g.mat * g.matᵀ = 1 := mul_eq_one_comm.mpr g.orth

instance : Mul G := ⟨fun g h => ⟨g.mat * h.mat, by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.matᵀ,
      orth, Matrix.one_mul, orth]
  · rw [← Matrix.mulVec_mulVec]
    rcases h.dt_or with h'|h'
    · rw [h']; exact g.dt_or
    · rw [h', Matrix.mulVec_neg]
      rcases g.dt_or with t|t
      · right; rw [t]
      · left; rw [t, neg_neg]⟩⟩

instance : One G := ⟨⟨1, by simp [IsRotation]⟩⟩

lemma dt_transpose : g.matᵀ *ᵥ dt = g.mat *ᵥ dt := by
  have e : g.matᵀ *ᵥ (g.mat *ᵥ dt) = dt := by
    rw [Matrix.mulVec_mulVec, orth, Matrix.one_mulVec]
  rcases g.dt_or with t|t
  · rw [t] at e ⊢; exact e
  · rw [t, Matrix.mulVec_neg] at e
    rw [t]; exact neg_eq_iff_eq_neg.mp e

instance : Inv G := ⟨fun g => ⟨g.matᵀ, by
  constructor
  · rw [Matrix.transpose_transpose, orth']
  · rw [g.dt_transpose]
    exact g.dt_or⟩⟩

lemma mat_mul : (g*h).mat = g.mat * h.mat := rfl
lemma mat_one : mat 1 = 1 := rfl
lemma mat_inv : g⁻¹.mat = g.matᵀ := rfl

instance : Group G where
  mul_assoc g h i := injective_mat <| Matrix.mul_assoc g.mat h.mat i.mat
  one_mul g := injective_mat <| Matrix.one_mul g.mat
  mul_one g := injective_mat <| Matrix.mul_one g.mat
  inv_mul_cancel g := injective_mat g.orth

instance : MetricSpace G := by unfold G; infer_instance

lemma continuous_mat : Continuous mat := continuous_subtype_val

instance : MeasurableSpace G := borel G
instance : BorelSpace G := ⟨rfl⟩

instance : IsTopologicalGroup G where
  continuous_mul := by
    unfold G
    exact continuous_induced_rng.mpr ((continuous_mat.comp continuous_fst).mul
      (continuous_mat.comp continuous_snd))
  continuous_inv := by
    unfold G
    exact continuous_induced_rng.mpr continuous_mat.matrix_transpose

/-- Closed, bounded. -/
lemma closed : IsClosed {m | IsRotation m} :=
  (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
    ((isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const).union
      (isClosed_eq (continuous_id.matrix_mulVec continuous_const) continuous_const))

lemma col (j : Fin 4) : ∑ i, (g.mat i j) ^ 2 = 1 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, pow_two] using
    congrArg (fun a : M => a j j) g.orth

lemma entry (i j : Fin 4) : |g.mat i j| ≤ 1 := by
  rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, ← g.col j]
  exact Finset.single_le_sum (f := fun i => (g.mat i j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma bound : ‖g.mat‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).mpr g.entry

instance : CompactSpace G := by
  refine isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : M) 1).of_isClosed_subset closed ?_)
  intro m hm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact bound ⟨m, hm⟩

/-! ## Action on spacetime and directions -/

def sign : ℝ := (g.mat *ᵥ dt) 0

lemma sign_or : g.sign = 1 ∨ g.sign = -1 := by
  rcases g.dt_or with t|t
  · left; rw [sign, t]; rfl
  · right; rw [sign, t]; rfl

lemma dt_eq : g.mat *ᵥ dt = g.sign • dt := by
  rcases g.dt_or with t|t <;> simp only [sign, t, dt_zero, Pi.neg_apply, one_smul, neg_smul]

lemma sign_sq : g.sign^2 = 1 := by rcases g.sign_or with t|t <;> rw [t] <;> norm_num

lemma det_ne : g.mat.det ≠ 0 := Matrix.det_ne_zero_of_left_inverse g.orth

lemma dot (x y : V 4) : g.mat *ᵥ x ⬝ᵥ g.mat *ᵥ y = x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth,
    Matrix.one_mulVec]

lemma time (x : V 4) : (g.mat *ᵥ x) 0 = g.sign * x 0 := by
  rw [← dt_dotProduct (p := g.mat *ᵥ x), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dt_transpose,
    dt_eq, smul_dotProduct, dt_dotProduct, smul_eq_mul]

def space : V 3 →L[ℝ] V 3 :=
  LinearMap.toContinuousLinearMap {
    toFun x := sp (g.mat *ᵥ tx 0 x)
    map_add' x y := by rw [← zero_add (0 : ℝ), tx_add, Matrix.mulVec_add, sp_add, zero_add]
    map_smul' a x := by
      conv_lhs => rw [← mul_zero a, tx_smul, Matrix.mulVec_smul, sp_smul]
      rfl
  }

lemma space_apply (x : V 3) : g.space x = sp (g.mat *ᵥ tx 0 x) := rfl

lemma spatial (x : V 4) : sp (g.mat *ᵥ x) = g.space (sp x) := by
  have e : x = (x 0) • dt + tx 0 (sp x) := by
    rw [Ax.dt_eq, ← tx_single_zero, ← tx_smul, ← tx_add]
    simp
  conv_lhs => rw [e]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, dt_eq, sp_add, sp_smul, sp_smul]
  rw [Ax.dt_eq, sp_single_zero, smul_zero, smul_zero, zero_add]; rfl

lemma on_tx (t : ℝ) (x : V 3) :
    g.mat *ᵥ tx t x = tx (g.sign*t) (g.space x) := by
  conv_lhs => rw [← tx_sp (g.mat *ᵥ tx t x), time, tx_zero, spatial, sp_tx]

lemma on_zero (x : V 3) : g.mat *ᵥ tx 0 x = tx 0 (g.space x) := by rw [on_tx, mul_zero]

lemma shift (t : ℝ) (x : V 4) :
    g.mat *ᵥ shiftT t x = shiftT (t*g.sign) (g.mat *ᵥ x) := by
  rw [shiftT_eq_add_smul, shiftT_eq_add_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dt_eq,
    smul_smul]

lemma dot_tx (x y : V 3) : tx 0 x ⬝ᵥ tx 0 y = x ⬝ᵥ y := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [tx_zero, mul_zero, tx_succ, zero_add]
  rfl

lemma dot_space (x y : V 3) : g.space x ⬝ᵥ g.space y = x ⬝ᵥ y := by
  rw [← dot_tx, ← g.on_zero, ← g.on_zero, dot, dot_tx]

lemma rad_space (x : V 3) : rad (g.space x) = rad x := by rw [rad, dot_space]; rfl

lemma radius (x : V 4) : srad (g.mat *ᵥ x) = srad x := by rw [srad, spatial, rad_space]

lemma radial (x : V 4) : g.mat *ᵥ dr x = dr (g.mat *ᵥ x) := by
  rw [dr, on_zero, map_smul, dr, radius, spatial]

open sph

/-- Action on directions. -/
def onS (n : S2) : S2 :=
  ⟨g.space n.1, by rw [dot_space]; exact n.2⟩

lemma val_onS (n : S2) : (g.onS n).1 = g.space n.1 := rfl

lemma one_onS (n : S2) : onS 1 n = n := by
  apply Subtype.ext
  rw [val_onS, space_apply, mat_one, Matrix.one_mulVec, sp_tx]

lemma mul_onS (n : S2) : (g*h).onS n = g.onS (h.onS n) := by
  apply Subtype.ext
  rw [val_onS, space_apply, mat_mul, ← Matrix.mulVec_mulVec, spatial, ← space_apply]
  rfl

lemma nonzero {x : V 3} (hx : x ≠ 0) : g.space x ≠ 0 := by
  rwa [← rad_pos_iff, rad_space, rad_pos_iff]

lemma on_toSph {x : V 3} (hx : x ≠ 0) : toSph (g.space x) = g.onS (toSph x) := by
  apply Subtype.ext
  change incl (toSph _) = g.space (incl (toSph _))
  rw [incl_toSph (g.nonzero hx), incl_toSph hx, dir, rad_space, dir, map_smul]

lemma vmv (u x : V 4) : Matrix.vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
  rw [Matrix.vecMulVec_mulVec]
  exact funext fun _ => mul_comm _ _

private lemma house (x y : V 4) (e : x ⬝ᵥ x = y ⬝ᵥ y) (t : x 0 = y 0) :
    ∃ g : G, g.mat *ᵥ x = y := by
  by_cases h : x = y
  · exact ⟨1, by rw [mat_one, Matrix.one_mulVec, h]⟩
  let u := x-y
  have ne : u ⬝ᵥ u ≠ 0 := by
    rw [← rad_sq]; exact pow_ne_zero _ (rad_pos_iff.mpr (sub_ne_zero.mpr h)).ne'
  let c := 2 / (u ⬝ᵥ u)
  have cm : c * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ _ ne
  refine ⟨⟨1 - c • Matrix.vecMulVec u u, ?_⟩, ?_⟩
  · constructor
    · rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.transpose_vecMulVec, sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul,
        smul_smul c (u ⬝ᵥ u), cm, two_smul, smul_add]
      abel
    · left
      have z : u ⬝ᵥ dt = 0 := by
        rw [dotProduct_comm, dt_dotProduct]; exact sub_eq_zero.mpr t
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vmv, z, zero_smul,
        smul_zero, sub_zero]
  · have a : u ⬝ᵥ x = u ⬝ᵥ u / 2 := by
      unfold u
      rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, e, dotProduct_comm x y]
      ring
    change (1 - c • Matrix.vecMulVec u u) *ᵥ x = y
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, vmv, smul_smul, a,
      ← mul_div_assoc, cm]
    norm_num [u]

lemma transitive (n n' : S2) : ∃ g : G, g.onS n = n' := by
  obtain ⟨g, hg⟩ := house (tx 0 n.1) (tx 0 n'.1) (by rw [dot_tx, dot_tx, n.property, n'.property])
    rfl
  exact ⟨g, Subtype.ext (by rw [val_onS, space_apply, hg, sp_tx])⟩

/-! ### Special symmetries -/

def axis (z : ℝ) : G :=
  ⟨rotM z, by
    constructor
    · rw [transpose_rotM, ← rotM_add, neg_add_cancel, rotM_zero]
    · left
      rw [rotM_mulVec]
      apply ext4 <;> simp [rot, dt]⟩

def flip : G :=
  ⟨revM, by
    constructor
    · rw [transpose_revM, revM_mul_self]
    · right
      rw [revM_mulVec]
      apply ext4 <;> simp [rev, dt]⟩

def parity : G :=
  ⟨Matrix.diagonal (vec4 1 (-1) (-1) (-1)), by
    constructor
    · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      suffices (fun i => vec4 (1:ℝ) (-1) (-1) (-1) i * vec4 1 (-1) (-1) (-1) i) = 1 by
        rw [this]; simp
      apply ext4 <;> simp
    · left
      apply ext4 <;> simp [Matrix.mulVec_diagonal, dt]⟩

lemma parity_onS (n : S2) : (parity.onS n).1 = -n.1 := by
  rw [val_onS, space_apply]
  change sp (Matrix.diagonal (vec4 1 (-1) (-1) (-1)) *ᵥ _) = _
  funext i
  simp only [sp, Matrix.mulVec_diagonal, tx_succ, Pi.neg_apply]
  fin_cases i <;> exact neg_one_mul _

end G

/-! ## The smoothing kernel -/
open MeasureTheory

abbrev vol : Measure G := Measure.haar

instance : Measure.IsMulRightInvariant vol where
  map_mul_right_eq_self g := by
    have h := MonoidHom.measurePreserving (f := (MulAut.conj g⁻¹).toMonoidHom)
      (μ := vol) (ν := vol) (by
        change Continuous (fun x => g⁻¹ * x * _)
        exact (continuous_const.mul continuous_id).mul continuous_const)
      (MulAut.conj g⁻¹).surjective rfl
    have r := ((measurePreserving_mul_left vol g).comp h).map_eq
    change Measure.map (fun x => g * (g⁻¹*x*(g⁻¹)⁻¹)) vol = _ at r
    simpa only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul] using r

lemma integrable_vol {E : Type*} [NormedAddCommGroup E] {f : G → E}
    (h : Continuous f) : Integrable f vol :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)

def peak (g : G) := 5 + g.mat.trace

lemma continuous_peak : Continuous peak :=
  continuous_const.add G.continuous_mat.matrix_trace

lemma peak_pos (g : G) : 0 < peak g := by
  have h : -4 ≤ g.mat.trace := by
    have ht : ∑ _ : Fin 4, (-1 : ℝ) ≤ g.mat.trace :=
      Finset.sum_le_sum fun i _ => neg_le_of_abs_le (g.entry i i)
    norm_num at ht; exact ht
  unfold peak; linarith

private lemma trace_pos {A : M} (h : A ≠ 0) : 0 < (Aᵀ * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  obtain ⟨j, i, e⟩ : ∃ j i, A i j ≠ 0 := by
    by_contra! r
    exact h (Matrix.ext fun i j => r j i)
  refine Finset.sum_pos' (fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
    ⟨j, Finset.mem_univ _, Finset.sum_pos' (fun i _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero e⟩⟩

lemma peak_max {g : G} (h : g ≠ 1) : peak g < peak 1 := by
  have hn := trace_pos (A := g.mat - 1) (sub_ne_zero.mpr (G.injective_mat.ne h))
  rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, one_mul, mul_sub, mul_one, g.orth,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_transpose] at hn
  unfold peak
  rw [G.mat_one]
  linarith only [hn]

/-- Degree-`N` central approximate identity. -/
def kernel (N : ℕ) (g : G) := (∫ h, peak h ^ N ∂vol)⁻¹ * peak g ^ N

lemma central (N : ℕ) (g h : G) : kernel N (g*h) = kernel N (h*g) := by
  suffices e : peak (g*h) = peak (h*g) by rw [kernel, e]; rfl
  rw [peak, peak, G.mat_mul, G.mat_mul, Matrix.trace_mul_comm]

lemma kernel_continuous (N : ℕ) : Continuous (kernel N) :=
  continuous_const.mul (continuous_peak.pow N)

private lemma peak_integral (N : ℕ) : 0 < ∫ g, peak g ^ N ∂vol :=
  integral_pos_of_integrable_nonneg_nonzero (continuous_peak.pow N)
    (integrable_vol (continuous_peak.pow N)) (fun g => pow_nonneg (peak_pos g).le _)
    (pow_pos (peak_pos 1) _).ne'

lemma kernel_nonneg (N : ℕ) (g : G) : 0 ≤ kernel N g :=
  mul_nonneg (inv_nonneg.mpr (peak_integral N).le) (pow_nonneg (peak_pos _).le _)

lemma kernel_integral (N : ℕ) : ∫ g, kernel N g ∂vol = 1 := by
  unfold kernel
  rw [integral_const_mul, inv_mul_cancel₀ (peak_integral N).ne']

section Average

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def avg (N : ℕ) (f : G → E) : E := ∫ g, kernel N g • f g ∂vol

variable {f : G → E}

lemma avg_lim [CompleteSpace E] (hf : Continuous f) :
    Tendsto (fun N => avg N f) atTop (𝓝 (f 1)) := by
  simp only [avg, kernel, mul_smul, integral_smul]
  simpa only [Measure.restrict_univ] using
    tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
      (μ := vol) isCompact_univ continuous_peak.continuousOn
      (fun g _ h => peak_max h) (fun g _ => (peak_pos g).le) (peak_pos 1)
      (by simp) hf.continuousOn

lemma norm_avg (N : ℕ) {C : ℝ} (h : ∀ g, ‖f g‖ ≤ C) : ‖avg N f‖ ≤ C := by
  have e : (∫ g, kernel N g * C ∂vol) = C := by
    rw [integral_mul_const, kernel_integral, one_mul]
  exact (norm_integral_le_of_norm_le (integrable_vol ((kernel_continuous N).mul continuous_const))
    (Eventually.of_forall fun g => by
      rw [norm_smul, Real.norm_of_nonneg (kernel_nonneg _ _)]
      exact mul_le_mul_of_nonneg_left (h g) (kernel_nonneg _ _))).trans_eq e

lemma avg_shift (N : ℕ) (h : G) (f : G → E) :
    avg N (fun g => f (g*h)) = ∫ g, kernel N (g*h⁻¹) • f g ∂vol := by
  symm
  rw [← integral_mul_right_eq_self _ h]
  simp only [mul_inv_cancel_right, avg]

lemma avg_central (N : ℕ) (h : G) (f : G → E) :
    avg N (fun g => f (g*h)) = avg N (fun g => f (h*g)) := by
  rw [avg_shift, ← integral_mul_left_eq_self _ h]
  simp only [central N _ h⁻¹, inv_mul_cancel_left, avg]

lemma avg_integrable (N : ℕ) (hf : Continuous f) :
    Integrable (fun g => kernel N g • f g) vol :=
  integrable_vol ((kernel_continuous N).smul hf)

lemma avg_map [CompleteSpace E] [CompleteSpace F] (N : ℕ) (L : E →L[ℝ] F)
    (hf : Continuous f) : L (avg N f) = avg N (fun g => L (f g)) := by
  rw [avg, ← L.integral_comp_comm (avg_integrable N hf)]
  simp only [map_smul, avg]

lemma avg_zero (N : ℕ) : avg N (fun _ => (0:E)) = 0 := by simp only [avg, smul_zero, integral_zero]

lemma avg_sub (N : ℕ) {u : G → E} (hf : Continuous f) (hu : Continuous u) :
    avg N f - avg N u = avg N (fun g => f g - u g) := by
  rw [avg, avg, ← integral_sub (avg_integrable N hf) (avg_integrable N hu)]
  simp only [avg, smul_sub]

end Average

/-! ## Finite interpolation

The angular classes are defined by finite interpolation conditions on the
orbit of a field. In this form it is easy to see that they are preserved
by equivariant linear operations of various kinds.
-/

structure Grid where
  size : ℕ
  nodes : Fin size → G
  weights : G → Fin size → ℝ

variable {E F : Type*}

def Interp [AddCommMonoid E] [Module ℝ E] (d : Grid) (f : G → E) : Prop :=
  ∀ g, f g = ∑ i, d.weights g i • f (d.nodes i)

namespace Interp

variable [AddCommGroup E] [Module ℝ E] {d : Grid} {f u : G → E}

lemma zero : Interp d (fun _ => (0:E)) := by intro; simp

lemma add (hf : Interp d f) (hu : Interp d u) : Interp d (fun g => f g + u g) := by
  intro g
  dsimp only
  rw [hf g, hu g, ← Finset.sum_add_distrib]
  simp only [smul_add]

lemma smul (hf : Interp d f) (c : ℝ) : Interp d (fun g => c • f g) := by
  intro g
  dsimp only
  rw [hf g, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm ..

lemma sub (hf : Interp d f) (hu : Interp d u) : Interp d (fun g => f g - u g) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hf.add (hu.smul (-1))

lemma map [AddCommGroup F] [Module ℝ F] (hf : Interp d f) (L : E →ₗ[ℝ] F) :
    Interp d (fun g => L (f g)) := by
  intro g
  dsimp only
  rw [hf g, map_sum]
  simp only [map_smul]

end Interp

lemma exists_grid (p : Submodule ℝ (G → ℝ)) (hp : p.FG) :
    ∃ d, ∀ f ∈ p, Interp d f := by
  classical
  let := Module.Finite.of_fg hp
  let v (g : G) : p →ₗ[ℝ] ℝ := (LinearMap.proj g).comp p.subtype
  let q := Submodule.span ℝ (range v)
  have hq : q.FG := Module.Finite.iff_fg.mp inferInstance
  -- Finite subset nodes.
  obtain ⟨s, hs, eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hq
  let e := (Fintype.equivFin s).symm
  let b := fun i => (e i).val
  choose nodes hn using show ∀ i, ∃ g, v g = b i from fun i => hs (e i).property
  have eb : range b = s := (e.surjective.range_comp _).trans Subtype.range_val
  have hs' (g) : v g ∈ Submodule.span ℝ (range b) := by
    rw [eb, ← eq]
    exact Submodule.subset_span (mem_range_self g)
  choose w hw using fun g => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hs' g)
  refine ⟨⟨_, nodes, w⟩, fun f hf g => ?_⟩
  have h := LinearMap.congr_fun (hw g).symm (⟨f, hf⟩ : p)
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, ← hn] at h
  exact h

/-- Filter of grids eventually interpolating any given finite-dimensional
space of coefficient functions. -/
def fine : Filter Grid :=
  map (fun s : Finset (G → ℝ) =>
    (exists_grid (Submodule.span ℝ (s : Set (G → ℝ)))
      (Submodule.fg_span (Finset.finite_toSet s))).choose) atTop

instance : fine.NeBot := by classical unfold fine; infer_instance

lemma fine_fg (p : Submodule ℝ (G → ℝ)) (hp : p.FG) :
    ∀ᶠ d in fine, ∀ f ∈ p, Interp d f := by
  obtain ⟨s, rfl⟩ := hp
  rw [fine, eventually_map]
  filter_upwards [eventually_ge_atTop s] with t ht f hf
  exact (exists_grid _ (Submodule.fg_span (Finset.finite_toSet t))).choose_spec _
    (Submodule.span_mono ht hf)

variable {X : Type*}

/-- Finite rank coefficients. -/
def Low (f : G → X → ℝ) : Prop :=
  ∃ p : Submodule ℝ (G → ℝ), p.FG ∧ ∀ x, (fun g => f g x) ∈ p

namespace Low
variable {f h : G → X → ℝ}

lemma interp (hf : Low f) : ∀ᶠ d in fine, ∀ x, Interp d (fun g => f g x) := by
  obtain ⟨p, hp, h⟩ := hf
  exact (fine_fg p hp).mono fun _ h' x => h' _ (h x)

lemma left (k : G → ℝ) : Low (fun g (_ : X) => k g) :=
  ⟨_, Submodule.fg_span_singleton k, fun _ => Submodule.mem_span_singleton_self k⟩

lemma right (k : X → ℝ) : Low (fun _ x => k x) :=
  ⟨_, Submodule.fg_span_singleton (fun _ => 1), fun x =>
    Submodule.mem_span_singleton.mpr ⟨k x, funext fun _ => mul_one _⟩⟩

lemma add (hf : Low f) (hh : Low h) : Low (fun g x => f g x + h g x) := by
  obtain ⟨_, hp, p⟩ := hf
  obtain ⟨_, hq, q⟩ := hh
  exact ⟨_, hp.sup hq, fun x => Submodule.add_mem_sup (p x) (q x)⟩

lemma neg (hf : Low f) : Low (fun g x => -f g x) := by
  obtain ⟨p, hp, e⟩ := hf; exact ⟨_, hp, fun x => p.neg_mem (e x)⟩

lemma mul (hf : Low f) (hh : Low h) : Low (fun g x => f g x * h g x) := by
  obtain ⟨_, hp, p⟩ := hf
  obtain ⟨_, hq, q⟩ := hh
  exact ⟨_, hp.mul hq, fun x => Submodule.mul_mem_mul (p x) (q x)⟩

lemma sub (hf : Low f) (hh : Low h) : Low (fun g x => f g x - h g x) := by
  simpa only [sub_eq_add_neg] using hf.add hh.neg

lemma pow (hf : Low f) (n : ℕ) : Low (fun g x => f g x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact left _
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

lemma sum {ι : Type*} (s : Finset ι) {u : G → X → ι → ℝ}
    (h : ∀ i, Low (fun g x => u g x i)) : Low (fun g x => ∑ i ∈ s, u g x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact left _
  | insert i _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end Low

lemma kernel_low (N : ℕ) : Low (fun g h => kernel N (h*g⁻¹)) := by
  simp only [kernel, peak, G.mat_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine (Low.left _).mul (((Low.left _).add ?_).pow _)
  refine Low.sum _ (fun i => Low.sum _ (fun j => ?_))
  exact (Low.right _).mul (Low.left _)

def GoodFor (N : ℕ) (d : Grid) : Prop :=
  ∀ h, Interp d (fun g => kernel N (h*g⁻¹))

lemma fine_good (N : ℕ) : ∀ᶠ d in fine, GoodFor N d := (kernel_low N).interp

lemma GoodFor.avg [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {d : Grid}
    (hd : GoodFor N d) {f : G → E} (hf : Continuous f) :
    Interp d (fun h => avg N (fun g => f (g*h))) := by
  intro h
  simp only [avg_shift]
  let k (h g : G) := kernel N (g*h⁻¹)
  have c (h : G) : Continuous (k h) :=
    (kernel_continuous N).comp (continuous_id.mul continuous_const)
  simp only [← integral_smul]
  rw [← integral_finsetSum]
  case hf =>
    exact fun i _ => integrable_vol
      (continuous_const.smul ((c (d.nodes i)).smul hf))
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  dsimp only
  have hk : kernel N (g*h⁻¹) = ∑ i, d.weights h i • k (d.nodes i) g := hd g h
  rw [hk, Finset.sum_smul]
  simp only [smul_eq_mul, mul_smul, k]

end

/-!
# Finite angular bands

A field in an angular band obeys a fixed interpolation condition under
rotation. We also impose invariance under a set of required symmetries,
for the two problems in ADS respectively.

The traces are finite dimensional. We use `Slice` and its evaluation maps.
There is no canonical projection required: equivariant operators preserve
bands automatically.
-/

section
open SmoothBranching.Extensions

structure Band where
  grid : Grid
  symmetries : Set G

def screen (d : Grid) : Band := ⟨d, {G.parity}⟩

def bolt (d : Grid) : Band := ⟨d, insert G.flip (range G.axis)⟩

variable {E F : Type*}

structure Mode [AddCommGroup E] [Module ℝ E] (b : Band) (f : G → E) : Prop where
  interp : Interp b.grid f
  fixed : ∀ g ∈ b.symmetries, f g = f 1

namespace Mode

variable {b : Band}

section
variable [AddCommGroup E] [Module ℝ E] {f h : G → E}

lemma zero : Mode b (fun _ => (0:E)) := ⟨.zero, fun _ _ => rfl⟩

lemma add (hf : Mode b f) (hh : Mode b h) : Mode b (fun g => f g + h g) :=
  ⟨hf.interp.add hh.interp, fun _ e => congrArg₂ _ (hf.fixed _ e) (hh.fixed _ e)⟩

lemma sub (hf : Mode b f) (hh : Mode b h) : Mode b (fun g => f g - h g) :=
  ⟨hf.interp.sub hh.interp, fun _ e => congrArg₂ _ (hf.fixed _ e) (hh.fixed _ e)⟩

lemma smul (hf : Mode b f) (c : ℝ) : Mode b (fun g => c • f g) :=
  ⟨hf.interp.smul _, fun _ e => congrArg _ (hf.fixed _ e)⟩

lemma cong (hf : Mode b f) (e : ∀ g, h g = f g) : Mode b h := (funext e).symm ▸ hf

variable [AddCommGroup F] [Module ℝ F]

lemma map (hf : Mode b f) (L : E →ₗ[ℝ] F) : Mode b (fun g => L (f g)) :=
  ⟨hf.interp.map L, fun _ e => congrArg L (hf.fixed _ e)⟩

lemma pair {q : G → F} (hf : Mode b f) (hq : Mode b q) :
    Mode b (fun g => (f g, q g)) := by
  refine ⟨fun g => Prod.ext ?_ ?_,
    fun _ e => congrArg₂ _ (hf.fixed _ e) (hq.fixed _ e)⟩
  · rw [Prod.fst_sum]; exact hf.interp g
  · rw [Prod.snd_sum]; exact hq.interp g

end

lemma diff [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {x : E} {u : G → E → F} (h : ∀ᶠ y in 𝓝 x, Mode b (fun g => u g y))
    (d : ∀ g, DifferentiableAt ℝ (u g) x) :
    Mode b (fun g => fderiv ℝ (u g) x) := by
  constructor
  · intro g
    let w := b.grid.weights g
    let v i := u (b.grid.nodes i)
    have e : u g =ᶠ[𝓝 x] fun y => ∑ i, w i • v i y := h.mono fun y hy => hy.interp g
    simp only
    rw [e.fderiv_eq]
    exact (HasFDerivAt.fun_sum (A := fun i y => w i • v i y) (fun i _ =>
      (d _).hasFDerivAt.const_smul _)).fderiv
  · intro g hg
    exact EventuallyEq.fderiv_eq (h.mono fun _ hy => hy.fixed g hg)

lemma pi [AddCommGroup E] [Module ℝ E] {ι : Type*} {f : G → ι → E}
    (h : ∀ i, Mode b (fun g => f g i)) : Mode b f :=
  ⟨fun g => funext fun i => by rw [Finset.sum_apply]; exact (h i).interp g,
    fun g hg => funext fun i => (h i).fixed g hg⟩

end Mode

open sph

/-! ## Directions and traces -/

def ray (r : ℝ) (n : S2) : V 4 := tx 0 (r • n.1)

def dirn (x : V 4) : S2 := toSph (sp x)

def slice (f : V 4 → E) (r : ℝ) : S2 → E := f ∘ ray r

variable {r : ℝ} {x : V 4}

lemma rad_ray (hr : 0 < r) (n : S2) : srad (ray r n) = r := by
  rw [srad, ray, sp_tx, rad_smul, abs_of_pos hr, show rad n.1 = 1 from rad_incl n, mul_one]

lemma dirn_ray (hr : 0 < r) (n : S2) : dirn (ray r n) = n := by
  rw [dirn, ray, sp_tx, toSph_smul hr]
  exact toSph_incl n

lemma ray_dirn (x : V 4) : ray (srad x) (dirn x) = shiftT (-(x 0)) x := by
  rw [ray, shiftT, add_neg_cancel]
  change tx 0 (rad (sp x) • incl (toSph _)) = _
  rw [rad_smul_incl_toSph]

lemma slice_dirn {u : V 4 → E} (h : StationaryAt u x) :
    slice u (srad x) (dirn x) = u x := by
  change u (ray _ _) = _
  rw [ray_dirn, h]

lemma dirn_shift (x : V 4) (t : ℝ) : dirn (shiftT t x) = dirn x := by
  rw [dirn, shiftT, sp_tx]; rfl

lemma G.on_ray (g : G) (r : ℝ) (n : S2) :
    g.mat *ᵥ ray r n = ray r (g.onS n) := by rw [ray, g.on_zero, map_smul]; rfl

lemma G.on_dirn (g : G) (hx : 0 < srad x) :
    dirn (g.mat *ᵥ x) = g.onS (dirn x) := by
  rw [dirn, g.spatial]
  exact g.on_toSph (rad_pos_iff.mp hx)

lemma cd_ray (n : S2) : ContDiff ℝ ∞ (fun t => ray t n) :=
  contDiff_const.tx (contDiff_id.smul contDiff_const)

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def Nice (f : S2 → E) : Prop := ∀ x : V 3, x ≠ 0 → ContDiffAt ℝ ∞ (f ∘ toSph) x

lemma nice_ray (r : ℝ) : Nice (ray r) := by
  intro x hx
  have h : ContDiffAt ℝ ∞ (incl ∘ toSph) x :=
    (contDiffAt_dir hx).congr_of_eventuallyEq (eventually_incl_toSph hx)
  exact contDiffAt_const.tx ((contDiffAt_const (c := r)).smul h)

lemma nice_slice {u : V 4 → E}
    (h : ∀ n, ContDiffAt ℝ ∞ u (ray r n)) : Nice (slice u r) :=
  fun x hx => (h (toSph x)).comp (f := ray r ∘ toSph) x (nice_ray r x hx)

lemma Nice.continuous {u : S2 → E} (h : Nice u) : Continuous u := by
  refine continuous_iff_continuousAt.mpr fun n => ?_
  have e : u = (u ∘ toSph) ∘ incl := funext fun m => by simp only [Function.comp_apply, toSph_incl]
  rw [e]
  exact (h _ (incl_ne_zero n)).continuousAt.comp continuous_subtype_val.continuousAt

lemma Nice.dir {u : S2 → E} (h : Nice u) (hx : 0 < srad x) :
    ContDiffAt ℝ ∞ (u ∘ dirn) x :=
  (h _ (rad_pos_iff.mp hx)).comp x contDiff_sp.contDiffAt

end

/-! ## Slices -/

structure Admissible (k : Rank) (b : Band) (u : S2 → k.R) : Prop where
  nice : Nice u
  symm : ∀ n, k.Symm (u n)
  mode : ∀ n, Mode b (fun g => k.pull g.mat (u (g.onS n)))

variable {k : Rank} {b : Band}

namespace Admissible

lemma zero : Admissible k b 0 where
  nice _ _ := contDiffAt_const
  symm _ := k.symm_zero
  mode _ := by simp only [Pi.zero_apply, Rank.pull_zero]; exact .zero

variable {u v : S2 → k.R}

lemma add (h : Admissible k b u) (j : Admissible k b v) :
    Admissible k b (u+v) where
  nice x hx := (h.nice x hx).add (j.nice x hx)
  symm n := (h.symm n).add (j.symm n)
  mode n := by simp only [Pi.add_apply, Rank.pull_add]; exact (h.mode n).add (j.mode n)

lemma smul (h : Admissible k b u) (c : ℝ) : Admissible k b (c • u) where
  nice x hx := (h.nice x hx).const_smul c
  symm n := (h.symm n).smul c
  mode n := by simp only [Pi.smul_apply, Rank.pull_smul]; exact (h.mode n).smul c

end Admissible

def SliceSub (k : Rank) (b : Band) : Submodule ℝ C(S2, k.R) where
  carrier := {u | Admissible k b u}
  zero_mem' := Admissible.zero
  add_mem' := Admissible.add
  smul_mem' c _ h := Admissible.smul h c

def Slice (k : Rank) (b : Band) : Type := SliceSub k b

instance : NormedAddCommGroup (Slice k b) := by unfold Slice; infer_instance
instance : NormedSpace ℝ (Slice k b) := inferInstanceAs (NormedSpace ℝ (SliceSub k b))

/-- Sampling directions for interpolation. -/
def Band.probe (b : Band) (i : Fin b.grid.size) : S2 := (b.grid.nodes i).onS (pole true)

namespace Slice

def val (u : Slice k b) : S2 → k.R := u.1

lemma valid (u : Slice k b) : Admissible k b u.val := u.2

def mk {u : S2 → k.R} (h : Admissible k b u) : Slice k b :=
  ⟨⟨u, h.nice.continuous⟩, h⟩

lemma mk_val {u : S2 → k.R} (h : Admissible k b u) : (mk h).val = u := rfl

lemma ext {u v : Slice k b} (e : ∀ n, u.val n = v.val n) : u = v :=
  Subtype.ext (ContinuousMap.ext e)

abbrev Samples (k : Rank) (b : Band) := Fin b.grid.size → k.R

def sample : Slice k b →ₗ[ℝ] Samples k b where
  toFun u i := u.val (b.probe i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sample_inj : Function.Injective (sample (k := k) (b := b)) := by
  intro u v h
  apply ext
  intro n
  obtain ⟨g, rfl⟩ := G.transitive (pole true) n
  apply k.pull_injective g.det_ne
  have eu := (u.valid.mode (pole true)).interp g
  have ev := (v.valid.mode (pole true)).interp g
  rw [eu, ev]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun x => _ • k.pull _ x) (congrFun h i)

instance : FiniteDimensional ℝ (Slice k b) :=
  FiniteDimensional.of_injective sample sample_inj

def eval (k : Rank) (b : Band) (n : S2) : Slice k b →L[ℝ] k.R :=
  LinearMap.toContinuousLinearMap
    { toFun u := u.val n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

lemma eval_apply (n : S2) (u : Slice k b) : eval k b n u = u.val n := rfl

lemma nice_eval : Nice (eval k b) := by
  let f := eval k b ∘ toSph
  have h : ContDiffOn ℝ ∞ f {0}ᶜ :=
    contDiffOn_clm_apply.mpr fun u x hx => (u.valid.nice x hx).contDiffWithinAt
  exact fun _ hx => h.contDiffAt (isOpen_compl_singleton.mem_nhds hx)

lemma exists_decoder :
    ∃ dec : Samples k b →L[ℝ] Slice k b, ∀ u, dec (sample u) = u := by
  obtain ⟨L, h⟩ := LinearMap.exists_leftInverse_of_injective
    (sample (k := k) (b := b)) (LinearMap.ker_eq_bot.mpr sample_inj)
  exact ⟨L.toContinuousLinearMap, fun u => LinearMap.congr_fun h u⟩

/-- Project any trace to the band, using samples only. -/
def proj (k : Rank) (b : Band) : (S2 → k.R) →ₗ[ℝ] Slice k b :=
  exists_decoder.choose.toLinearMap.comp
    ({ toFun f i := f (b.probe i), map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : (S2 → k.R) →ₗ[ℝ] Samples k b)

lemma proj_self (u : Slice k b) : proj k b u.val = u :=
  exists_decoder.choose_spec u

lemma proj_val {u : S2 → k.R} (h : Admissible k b u) : (proj k b u).val = u := by
  change (proj k b (mk h).val).val = u
  rw [proj_self, mk_val]

lemma proj_cd [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → S2 → k.R}
    {z : E} (h : ∀ i, ContDiffAt ℝ ∞ (fun x => u x (b.probe i)) z) :
    ContDiffAt ℝ ∞ (fun x => proj k b (u x)) z :=
  (exists_decoder (k := k) (b := b)).choose.contDiff.contDiffAt.comp
    (f := fun x i => u x (b.probe i)) z (contDiffAt_pi.mpr h)

end Slice

/-! ## Bands for exterior fields -/

def rotate (k : Rank) (g : G) (u : V 4 → k.R) (x : V 4) :=
  k.pull g.mat (u (g.mat *ᵥ x))

lemma rotate_one (u : V 4 → k.R) (x : V 4) : rotate k 1 u x = u x := by
  rw [rotate, G.mat_one, Matrix.one_mulVec, Rank.pull_one]

/-- Symmetry, regularity and band condition at a point. -/
structure Angular (k : Rank) (b : Band) (u : V 4 → k.R) (x : V 4) : Prop where
  symm : ∀ᶠ y in 𝓝 x, k.Symm (u y)
  near : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ u y
  time : StationaryAt u x
  mode : Mode b (fun g => rotate k g u x)

namespace Angular

variable {u v : V 4 → k.R}

lemma cd (h : Angular k b u x) : ContDiffAt ℝ ∞ u x := h.near.self_of_nhds

lemma fixed (h : Angular k b u x) (g : G) (hg : g ∈ b.symmetries) :
    rotate k g u x = u x := (h.mode.fixed g hg).trans (rotate_one ..)

lemma add (hu : Angular k b u x) (hv : Angular k b v x) : Angular k b (u+v) x where
  symm := (hu.symm.and hv.symm).mono fun _ h => h.1.add h.2
  near := (hu.near.and hv.near).mono fun _ h => h.1.add h.2
  time t := congrArg₂ (· + ·) (hu.time t) (hv.time t)
  mode := (hu.mode.add hv.mode).cong fun _ => Rank.pull_add ..

lemma smul (hu : Angular k b u x) (hx : 0 < srad x) {φ : ℝ → ℝ}
    (cd : ContDiff ℝ ∞ φ) : Angular k b (fun y => φ (srad y) • u y) x where
  symm := hu.symm.mono fun _ h => h.smul _
  near := (hu.near.and (continuous_srad.continuousAt.eventually (lt_mem_nhds hx))).mono
    fun y h => (cd.contDiffAt.comp y (contDiffAt_srad h.2)).smul h.1
  time := by intro t; simp only [srad_shiftT, hu.time t]
  mode := (hu.mode.smul (φ (srad x))).cong fun _ => by simp only [rotate, G.radius, Rank.pull_smul]

lemma sub (hu : Angular k b u x) (hv : Angular k b v x) : Angular k b (u-v) x where
  symm := (hu.symm.and hv.symm).mono fun _ h => h.1.sub h.2
  near := (hu.near.and hv.near).mono fun _ h => h.1.sub h.2
  time t := congrArg₂ (· - ·) (hu.time t) (hv.time t)
  mode := (hu.mode.sub hv.mode).cong fun g =>
    (k.pullL g.mat).map_sub _ _

lemma both {d : Grid} (h : Angular k (bolt d) u x) : k.Both u x where
  time := h.time
  axial z := by rw [← rotM_mulVec]; exact h.fixed (G.axis z) (.inr ⟨z, rfl⟩)
  reverse := by rw [← revM_mulVec]; exact h.fixed G.flip (.inl rfl)

end Angular

lemma slice_ok {u : V 4 → k.R} (hr : 0 < r)
    (h : ∀ x, srad x = r → Angular k b u x) : Admissible k b (slice u r) where
  nice := nice_slice fun n => (h _ (rad_ray hr n)).cd
  symm n := (h _ (rad_ray hr n)).symm.self_of_nhds
  mode n := by
    refine (h _ (rad_ray hr n)).mode.cong fun g => ?_
    simp only [slice, rotate, Function.comp_apply, G.on_ray]

def trace (k : Rank) (b : Band) (u : V 4 → k.R) (r : ℝ) : Slice k b :=
  Slice.proj k b (slice u r)

lemma trace_val {u : V 4 → k.R} (hr : 0 < r)
    (h : ∀ x, srad x = r → Angular k b u x) :
    (trace k b u r).val = slice u r :=
  Slice.proj_val (slice_ok hr h)

/-- Smooth on a neighborhood, also for ∞ (uniform neighborhood). -/
def Around [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (r : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 r, ContDiffAt ℝ ∞ f t

lemma trace_around {u : V 4 → k.R} (hr : 0 < r)
    (h : ∀ x, srad x = r → Angular k b u x) :
    Around (trace k b u) r := by
  have he (n : S2) : Around (fun t => slice u t n) r :=
    ((cd_ray n).continuous.continuousAt.eventually (h _ (rad_ray hr n)).near).mono
      fun t ht => ht.comp t (cd_ray n).contDiffAt
  have hu : ∀ᶠ t in 𝓝 r, ∀ i, ContDiffAt ℝ ∞ (fun t => slice u t (b.probe i)) t :=
    eventually_all.mpr fun _ => he _
  exact hu.mono fun _ => Slice.proj_cd

/-- Lift trace curve to exterior field. -/
def radial (u : ℝ → Slice k b) (x : V 4) : k.R :=
  (u (srad x)).val (dirn x)

lemma radial_slice (u : ℝ → Slice k b) (hr : 0 < r) : slice (radial u) r = (u r).val := by
  funext n
  simp only [slice, Function.comp_apply, radial, rad_ray hr, dirn_ray hr]

lemma angular_radial (hx : 0 < srad x) {u : ℝ → Slice k b} (h : Around u (srad x)) :
    Angular k b (radial u) x where
  symm := Eventually.of_forall fun y => (u _).valid.symm _
  near := by
    filter_upwards [continuous_srad.continuousAt.eventually (lt_mem_nhds hx),
      continuous_srad.continuousAt.eventually h] with y hy hey
    have he : ContDiffAt ℝ ∞ (Slice.eval k b ∘ dirn) y := Slice.nice_eval.dir hy
    exact he.clm_apply (hey.comp y (contDiffAt_srad hy))
  time := by intro t; rw [radial, srad_shiftT, dirn_shift]; rfl
  mode := ((u (srad x)).valid.mode (dirn x)).cong fun g => by simp only [rotate, radial, g.radius, g.on_dirn hx]

end

/-! # Rotation covariance for interior and screen operators -/

section

open Chart Engine Kerr

/-! ## Interior -/
section

variable (g : G) {x : V 4} {k : Rank} {R : ℝ}

namespace G

abbrev conj (u : M) : M := Rank.m.pull g.mat u

lemma conj_one : g.conj 1 = 1 := by
  rw [conj, Rank.pull_m, mul_one, g.orth]

lemma conj_mul (a b : M) : g.conj a * g.conj b = g.conj (a * b) := by
  simp only [conj, Rank.pull_m, mul_assoc]
  rw [← mul_assoc g.mat _ _, g.orth', one_mul]

lemma conj_vec (a b : V 4) :
    g.conj (Matrix.vecMulVec a b) = Matrix.vecMulVec (g.matᵀ *ᵥ a) (g.matᵀ *ᵥ b) := by
  rw [conj, Rank.pull_m, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose]

lemma cancel (v : V 4) : g.matᵀ *ᵥ (g.mat *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, g.orth, Matrix.one_mulVec]

lemma cancel' (v : V 4) : g.mat *ᵥ (g.matᵀ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, g.orth', Matrix.one_mulVec]

lemma conj_dt : g.conj (Matrix.vecMulVec dt dt) = Matrix.vecMulVec dt dt := by
  rw [conj_vec, dt_transpose]
  rcases g.dt_or with e | e <;> rw [e]
  exact Matrix.ext fun _ _ => neg_mul_neg ..

lemma conj_sub (a b : M) : g.conj (a - b) = g.conj a - g.conj b := Rank.pull_sub ..

lemma conj_add (a b : M) : g.conj (a + b) = g.conj a + g.conj b := Rank.pull_add ..

lemma conj_smul (r : ℝ) (a : M) : g.conj (r • a) = r • g.conj a := Rank.pull_smul ..

lemma conj_eta : g.conj (eta 4) = eta 4 := by
  have : eta 4 = 1 - (2:ℝ) • Matrix.vecMulVec dt dt := by
    have zz (j : Fin 4) : dt j = if j = 0 then 1 else 0 := by fin_cases j <;> rfl
    ext i j
    simp only [eta, Matrix.diagonal_apply, Fin.val_eq_zero_iff, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, zz]
    split_ifs <;> first | contradiction | subst_vars; contradiction | norm_num
  rw [this, conj_sub, conj_one, conj_smul, conj_dt]

lemma maps_ext (h : x ∈ extDom) : g.mat *ᵥ x ∈ extDom := by
  change 2 < srad _
  rw [g.radius]; exact h

lemma conj_bl [BLTheory] (h : x ∈ extDom) : g.conj (bl 0 (g.mat *ᵥ x)) = bl 0 x := by
  rw [bl_zero (g.maps_ext h), bl_zero h, g.radius, conj_add, conj_add, conj_smul, conj_smul,
    square, square, square, g.conj_eta, g.conj_dt, g.conj_vec, ← g.radial, g.cancel]

abbrev rot := g.mat.mulVecLin.toContinuousLinearMap

lemma jac (x : V 4) : jacmat (Matrix.mulVec g.mat) x = g.mat := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jacmat_mulVec]
  exact congrArg (fun L => L (Pi.single i 1)) (g.rot.fderiv (x := x))

lemma changeAt (x : V 4) : IsChange (Matrix.mulVec g.mat) x :=
  ⟨g.rot.contDiff.contDiffAt, by rw [g.jac]; exact g.det_ne⟩

lemma maps_screen (hx : x ∈ screenDom R) : g.mat *ᵥ x ∈ screenDom R := by
  simpa [screenDom, g.radius]

lemma commute : g.mat * inversion = inversion * g.mat := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_lhs => rw [← tx_sp (g.mat *ᵥ _), g.time, g.spatial, inversion_time, inversion_sp, map_neg]
  conv_rhs => rw [← tx_sp (inversion *ᵥ _), inversion_time, inversion_sp, g.time, g.spatial]

end G

variable {u f : V 4 → k.R} {n : ℕ∞ω}

lemma back_rotate : back k g.mat.mulVec u = rotate k g u := by
  funext y; rw [back_real, g.jac]; rfl

lemma cd_rotate (h : ContDiffAt ℝ n u (g.mat *ᵥ x)) :
    ContDiffAt ℝ n (rotate k g u) x :=
  k.contDiffAt_pull contDiffAt_const (h.comp x g.rot.contDiff.contDiffAt)

lemma regular_rotate (h : SRegular k n R u) : SRegular k n R (rotate k g u) where
  symm _ hx := (g.rot.continuous.continuousAt.eventually (h.symm _ (g.maps_screen hx))).mono
    fun _ hy => hy.pull _
  near_cd _ hx := (g.rot.continuous.continuousAt.eventually (h.near_cd _ (g.maps_screen hx))).mono
    fun _ hy => cd_rotate g hy
  time x hx t := by rw [rotate, rotate, g.shift, h.time _ (g.maps_screen hx) _]
  parity x hx := by
    rw [rotate, rotate, ← Rank.pull_mul, Matrix.mulVec_mulVec, g.commute, Rank.pull_mul,
      ← Matrix.mulVec_mulVec, h.parity _ (g.maps_screen hx)]

variable [BLTheory] [ReductionTheory]

lemma L_rotate (hx : x ∈ extDom) (hu : GoodTwo k false u (g.mat *ᵥ x)) :
    schwarzOp k (rotate k g u) x = rotate k g (schwarzOp k u) x := by
  have e := (ReductionTheory.natural_L k).real_back (g.changeAt x)
    (good_schwarz (g.maps_ext hx)) hu
  simp only [back_rotate] at e
  have ee : rotate .m g (bl 0) =ᶠ[𝓝 x] bl 0 :=
    (isOpen_extDom.eventually_mem hx).mono fun _ => g.conj_bl
  rw [L, jetTwo_congr ee] at e
  exact e

lemma SEq_rotate (hu : SWeak k R u) (hf : SEq k R u f) :
    SEq k R (rotate k g u) (rotate k g f) := by
  intro x hx
  have hy := g.maps_screen hx
  rw [L_rotate g (screenDom_sub hx)
    ⟨(hu.near_cd _ hy).self_of_nhds, hu.symm _ hy, True.intro⟩,
    rotate, rotate, hf hy]

end

/-! ## Screen -/

open Face

variable (g : G) {x : V 4} {u : V 4 → M}

def quad (m : M) (a b : V 4) : ℝ := a ⬝ᵥ m *ᵥ b

lemma pair_trace (a b : M) : EE.pair a b = (a * bᵀ).trace := rfl

namespace G

lemma conj_trace (m : M) : (g.conj m).trace = m.trace := by
  rw [conj, Rank.pull_m, Matrix.trace_mul_comm, ← mul_assoc, g.orth', one_mul]

lemma conj_transpose (m : M) : (g.conj m)ᵀ = g.conj mᵀ := by
  simp only [conj, Rank.pull_m, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]

lemma conj_neg (m : M) : g.conj (-m) = -g.conj m := Rank.pull_neg ..

lemma conj_pair (a b : M) : EE.pair (g.conj a) (g.conj b) = EE.pair a b := by
  rw [pair_trace, pair_trace, conj_transpose, conj_mul, conj_trace]

lemma dot_right (a b : V 4) : a ⬝ᵥ g.matᵀ *ᵥ b = g.mat *ᵥ a ⬝ᵥ b := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma quad_conj (m : M) (a b : V 4) :
    quad (g.conj m) a b = quad m (g.mat *ᵥ a) (g.mat *ᵥ b) := by
  rw [quad, conj, Rank.pull_m, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g.dot_right]; rfl

lemma conj_inv (m : M) : (g.conj m)⁻¹ = g.conj m⁻¹ := by
  simp only [conj, Rank.pull_m, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv g.orth,
    Matrix.inv_eq_left_inv g.orth', mul_assoc]

lemma on_conj (m : M) (a : V 4) :
    g.mat *ᵥ (g.conj m *ᵥ a) = m *ᵥ (g.mat *ᵥ a) := by
  rw [conj, Rank.pull_m, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, g.cancel']

variable (n : S2)

lemma on_radV : g.mat *ᵥ radV n = radV (g.onS n) := g.on_zero _

lemma on_pt : g.mat *ᵥ pt n = pt (g.onS n) := by rw [pt, g.on_zero, map_smul]; rfl

lemma conj_tang : g.conj (tang (g.onS n)) = tang n := by
  rw [tang, conj_sub, conj_one, conj_vec, ← g.on_radV, g.cancel]; rfl

lemma cut_conj (a : M) : cut n (g.conj a) = g.conj (cut (g.onS n) a) := by
  rw [Face.cut, Face.cut, ← g.conj_tang, conj_mul, conj_mul]

lemma conj_gam : g.conj (gam (g.onS n)) = gam n := by
  rw [gam, conj_sub, conj_tang, conj_smul, conj_dt]; rfl

lemma conj_gamUp : g.conj (gamUp (g.onS n)) = gamUp n := by
  rw [gamUp, conj_sub, conj_tang, conj_smul, conj_dt]; rfl

lemma tr_conj (a : M) : tr n (g.conj a) = tr (g.onS n) a := by
  rw [tr, ← g.conj_gamUp, conj_pair]; rfl

lemma tf_conj (a : M) : tf n (g.conj a) = g.conj (tf (g.onS n) a) := by
  rw [tf, tf, cut_conj, tr_conj, conj_sub, conj_smul, conj_gam]

end G

lemma adjust_zero (n : S2) : adjust n 0 0 = 0 := by simp [Face.adjust]

lemma kin_zero (u : V 4 → M) (n : S2) : kin u 0 0 n = tf n (u (pt n)) := by
  rw [kin, adjust_zero, sub_zero]

lemma rotate_pt (n : S2) (k : Rank) (v : V 4 → k.R) :
    rotate k g v (pt n) = k.pull g.mat (v (pt (g.onS n))) := by rw [rotate, g.on_pt]

lemma kin_rotate (n : S2) :
    kin (rotate .m g u) 0 0 n = g.conj (kin u 0 0 (g.onS n)) := by
  rw [kin_zero, kin_zero, rotate_pt]; exact g.tf_conj ..

/-! ### Covariance of the varied connection

Here needed for C¹ fields, not just smooth fields.
-/

namespace Connection

abbrev Ix := Fin 4
abbrev D := V 4 →L[ℝ] M
abbrev Array3 := Ix → Ix → Ix → ℝ

def contract (q : Array3) (a : V 4) : M := ∑ i, a i • Matrix.of (q i)

lemma contract_add (q q' : Array3) (a : V 4) :
    contract (q + q') a = contract q a + contract q' a := by
  rw [contract, contract, contract, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => smul_add ..

def side (d : D) (c : V 4) : M :=
  LinearMap.toMatrix' {
    toFun := fun v => d v *ᵥ c
    map_add' := by intros; simp [Matrix.add_mulVec]
    map_smul' := by intros; simp [Matrix.smul_mulVec] }

def low (d : D) (c : V 4) : M :=
  (EE.half : ℝ) • ((side d c)ᵀ + side d c - d c)

def slots (d : D) (i : Ix) := d (Pi.single i 1)

lemma side_mulVec (d : D) (c v : V 4) : side d c *ᵥ v = d v *ᵥ c :=
  LinearMap.toMatrix'_mulVec ..

lemma side_apply (d : D) (c : V 4) (i j : Ix) :
    side d c i j = ∑ k, slots d j i k * c k :=
  LinearMap.toMatrix'_apply ..

lemma d_apply (d : D) (c : V 4) (i j : Ix) :
    d c i j = ∑ k, c k * slots d k i j := by
  have : ∑ k, c k • (Pi.single k 1 : V 4) = c := by ext; simp [Pi.single_apply]
  conv_lhs => rw [← this]
  simp only [map_sum, map_smul, Matrix.sum_apply]; rfl

lemma low_apply (d : D) (c : V 4) (i j : Ix) :
    low d c i j = EE.half * ∑ k, c k * (slots d i j k + slots d j i k - slots d k i j) := by
  rw [low, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
    Matrix.transpose_apply, side_apply, side_apply, d_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

lemma contract_christ (m : M) (d : D) (a : V 4) :
    contract (EE.christ m (slots d)) a = low d (mᵀ *ᵥ a) := by
  ext i j
  simp only [contract, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, EE.christ,
    low_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def Compatible (d d' : D) : Prop :=
  ∀ v, d v = g.conj (d' (g.mat *ᵥ v))

variable {d d' : D} {g}

lemma side_conj (h : Compatible g d d') (c : V 4) :
    side d c = g.conj (side d' (g.mat *ᵥ c)) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← g.cancel (side _ _ *ᵥ _), ← g.cancel (g.conj _ *ᵥ _), g.on_conj, side_mulVec, side_mulVec,
    h, g.on_conj]

lemma low_conj (h : Compatible g d d') (c : V 4) :
    low d c = g.conj (low d' (g.mat *ᵥ c)) := by
  rw [low, low, side_conj h, g.conj_transpose, g.conj_smul, g.conj_sub, g.conj_add, h]

lemma christ_conj (h : Compatible g d d') (m : M) (a : V 4) :
    contract (EE.christ (g.conj m) (slots d)) a =
    g.conj (contract (EE.christ m (slots d')) (g.mat *ᵥ a)) := by
  rw [contract_christ, contract_christ, low_conj h, g.conj_transpose, g.on_conj]

variable (g)

lemma linInv_conj (m h : M) :
    EE.linInv (g.conj m) (g.conj h) = g.conj (EE.linInv m h) := by
  simp only [EE.linInv, EE.raise, g.conj_mul, g.conj_neg]

lemma dm_eq (h : DifferentiableAt ℝ u x) :
    EE.Spot.dm u x = slots (fderiv ℝ u x) := by
  funext k
  ext i j
  exact congrArg (fun l => l (Pi.single k 1)) (((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    |>.hasFDerivAt.comp x h.hasFDerivAt).fderiv)

lemma compatible (h : DifferentiableAt ℝ u (g.mat *ᵥ x)) :
    DifferentiableAt ℝ (rotate .m g u) x ∧
    Compatible g (fderiv ℝ (rotate .m g u) x) (fderiv ℝ u (g.mat *ᵥ x)) :=
  have hh := (Rank.m.pullL g.mat).toContinuousLinearMap.hasFDerivAt.comp x
    (h.hasFDerivAt.comp x g.rot.hasFDerivAt)
  ⟨hh.differentiableAt, fun v => congrArg (fun l => l v) hh.fderiv⟩

def delta (u : V 4 → M) := EE.Spot.linChrist (bl 0) u

variable [BLTheory]

lemma dbl (hx : x ∈ extDom) : DifferentiableAt ℝ (bl 0) x :=
  (metric_schwarz hx).contDiffAt.differentiableAt (by decide)

lemma compatible_bl (hx : x ∈ extDom) :
    Compatible g (fderiv ℝ (bl 0) x) (fderiv ℝ (bl 0) (g.mat *ᵥ x)) :=
  have e : rotate .m g (bl 0) =ᶠ[𝓝 x] bl 0 :=
    (isOpen_extDom.eventually_mem hx).mono fun _ => g.conj_bl
  by rw [← e.fderiv_eq]; exact (compatible _ (dbl (g.maps_ext hx))).2

lemma delta_cov (hx : x ∈ extDom) (h : DifferentiableAt ℝ u (g.mat *ᵥ x)) (a : V 4) :
    contract (delta (rotate .m g u) x) a =
      g.conj (contract (delta u (g.mat *ᵥ x)) (g.mat *ᵥ a)) := by
  have val : rotate .m g u x = g.conj (u (g.mat *ᵥ x)) := rfl
  rw [delta, delta, EE.Spot.linChrist, EE.Spot.linChrist, EE.linChrist, EE.linChrist,
    dm_eq (dbl hx), dm_eq (dbl (g.maps_ext hx)), dm_eq h, dm_eq (compatible g h).1,
    ← g.conj_bl hx, g.conj_inv, val, linInv_conj,
    contract_add, contract_add, g.conj_add,
    christ_conj (compatible g h).2, christ_conj (compatible_bl g hx)]

end Connection

open Connection

def pairL (m : M) : M →ₗ[ℝ] ℝ where
  toFun := EE.pair m
  map_add' a b := by
    simp only [pair_trace, Matrix.transpose_add, mul_add, Matrix.trace_add]
  map_smul' r a := by
    simp only [pair_trace, Matrix.transpose_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

lemma B_test (u : V 4 → M) (x a : V 4) :
    a ⬝ᵥ B u x = EE.pair (bl 0 x)⁻¹
      (contract (delta u x) ((bl 0 x)ᵀ *ᵥ a)) := by
  rw [contract, Matrix.mulVec_transpose]
  change _ = pairL _ (∑ _, _)
  rw [map_sum]
  simp only [map_smul]
  exact Matrix.dotProduct_mulVec ..

lemma bend_eq (u : V 4 → M) (n : S2) :
    bend u n =
      cut n (contract (delta u (pt n)) (radV n) +
        (1/9:ℝ) • (u (pt n) -
          (quad (u (pt n)) (radV n) (radV n) / 6) • gam n)) := rfl

lemma rad_pt (n : S2) : srad (pt n) = 3 := rad_ray (by norm_num) _

lemma ext_pt (n : S2) : pt n ∈ extDom := show 2 < srad _ from by rw [rad_pt]; norm_num

variable [BLTheory]

lemma B_rotate (hx : x ∈ extDom) (h : DifferentiableAt ℝ u (g.mat *ᵥ x)) :
    B (rotate .m g u) x = g.matᵀ *ᵥ B u (g.mat *ᵥ x) := by
  have e (a : V 4) : a ⬝ᵥ B (rotate .m g u) x = a ⬝ᵥ g.matᵀ *ᵥ B u (g.mat *ᵥ x) := by
    rw [g.dot_right, B_test, B_test, delta_cov g hx h, ← g.conj_bl hx, g.conj_inv, g.conj_pair,
      g.conj_transpose, g.on_conj]
  funext i
  simpa only [single_dotProduct, one_mul] using e (Pi.single i 1)

lemma bend_rotate (n : S2) (h : DifferentiableAt ℝ u (pt (g.onS n))) :
    bend (rotate .m g u) n = g.conj (bend u (g.onS n)) := by
  have v : rotate .m g u (pt n) = g.conj (u (pt (g.onS n))) := rotate_pt ..
  rw [bend_eq, bend_eq, delta_cov g (ext_pt n) (by rwa [g.on_pt]), g.on_pt, v, g.quad_conj, g.on_radV,
    ← g.cut_conj, g.conj_add, g.conj_smul, g.conj_sub, g.conj_smul, g.conj_gam]

lemma B_pt_rotate (n : S2) (h : DifferentiableAt ℝ u (pt (g.onS n))) :
    B (rotate .m g u) (pt n) = g.matᵀ *ᵥ B u (pt (g.onS n)) := by
  rw [B_rotate g (ext_pt n) (by rwa [g.on_pt]), g.on_pt]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Shoot

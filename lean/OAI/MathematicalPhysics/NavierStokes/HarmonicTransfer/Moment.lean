module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.ZonalPotentialAndStream
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Meridian.PlaneCoordinatesAndAreaCalculus
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Room
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ObservationCoordinates
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Basic
public import OAI.Analysis.AsymptoticField.Regular
public import OAI.Analysis.AsymptoticField.Point
public import OAI.Analysis.AsymptoticField.Integer
import OAI.Analysis.AsymptoticField.StandardScale.Elem
import OAI.Analysis.AsymptoticField.GrowthTac.Col.FieldTactic

/-!
# Harmonic tests, as meridian polynomials

The moments in Paper II A6.7 test against $Y_{k+1}$, here normalized as in
`Meridian.zpot`. To compute with their first and second derivatives conveniently
even on lifted data, we name (all derivatives of) the meridian polynomial,
in coordinates $(r,z)$ (not $(a,z)$), over arbitrary algebras.
This file also formulates the ripple condition of A3.4 (`Ripple`, `FullRank`,
`MovingLoop.Tested`); see `exists_ripple` in `FreeFlightSignal/FourierResponseAndAssembly.lean` for the actual
construction.
-/

open OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.FreeFlightSignal
open Analysis.AsymptoticField Set Meridian
open scoped FastCol

variable [Scale]

section
variable {R : Type} [CommRing R] [Algebra 𝓡 R]

namespace Moment

def coef (k i j h : ℕ) : 𝓡 :=
  zpotCoeff 𝓡 k h / 2 ^ h * (2 * h).descFactorial i * (k + 1 - 2 * h).descFactorial j

end Moment

/-- $∂_r^i ∂_z^j Y_{k+1}$ at meridian $(r,z)$. -/
def moment (k i j : ℕ) (x : R × R) : R :=
  ∑ h ∈ Finset.range (k + 2), algebraMap 𝓡 R (Moment.coef k i j h) *
    x.1 ^ (2 * h - i) * x.2 ^ (k + 1 - 2 * h - j)

/-- Differential of $Y_{k+1}$ on meridian vectors. -/
def grad (k : ℕ) (x v : R × R) : R :=
  moment k 1 0 x * v.1 + moment k 0 1 x * v.2

/-- Hessian of $Y_{k+1}$ on meridian vectors. -/
def hess (k : ℕ) (x v w : R × R) : R :=
  moment k 2 0 x * (v.1 * w.1) + moment k 0 2 x * (v.2 * w.2) +
    moment k 1 1 x * (v.1 * w.2 + v.2 * w.1)

/-!
## Exterior moment readout — integrands

These scalar polynomials are the volume and surface integrands for the
time derivative in Paper II A6.7. We only need meridian formulas because
the quiet film is swirl-free and axisymmetric. We include stress.
Degree of the zonal test is `k+1`.
-/

/-- Test against film volume. `L` is stress coefficient (load parameter
times string cutoff squared). -/
def bulk (k : ℕ) (x v : R × R) (L : R) : R :=
  hess k x v v - L * grad k x (1, 0)

/-- Test against the upper bank (subtract same on lower bank).
`T` is the tangent in the chosen curve parameter. The rotated tangent
points towards increasing film coordinate, and we include the radius
factor. -/
def edge (k : ℕ) (x v T : R × R) : R :=
  let N := (x.1 * T.2, -x.1 * T.1)
  (1 / 2 : 𝓡) • ((v.1 ^ 2 + v.2 ^ 2) * grad k x N) -
    grad k x v * (v.1 * N.1 + v.2 * N.2)

end

/-! ## Calculus of the moments -/

section Algebra

variable {R S : Type} [CommRing R] [CommRing S] [Algebra 𝓡 R] [Algebra 𝓡 S]
  (k i j : ℕ) (x v w : R × R)

theorem moment_map (φ : R →ₐ[𝓡] S) :
    moment k i j (φ x.1, φ x.2) = φ (moment k i j x) := by
  simp [moment]

theorem grad_map (φ : R →ₐ[𝓡] S) :
    grad k (φ x.1, φ x.2) (φ v.1, φ v.2) = φ (grad k x v) := by
  simp only [grad, moment_map, map_add, map_mul]

theorem hess_map (φ : R →ₐ[𝓡] S) :
    hess k (φ x.1, φ x.2) (φ v.1, φ v.2) (φ w.1, φ w.2) = φ (hess k x v w) := by
  simp only [hess, moment_map, map_add, map_mul]

theorem grad_smul (a : R) : grad k x (a • v) = a * grad k x v := by
  simp only [grad, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem hess_comm : hess k x v w = hess k x w v := by
  simp only [hess, mul_comm, add_comm]

theorem hess_add (u : R × R) :
    hess k x (v + u) w = hess k x v w + hess k x u w := by
  simp only [hess, Prod.fst_add, Prod.snd_add]
  ring

theorem hess_smul (a : R) : hess k x (a • v) w = a * hess k x v w := by
  simp only [hess, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem hess_diag_smul (a : R) :
    hess k x (a • v) (a • v) = a ^ 2 * hess k x v v := by
  rw [hess_smul, hess_comm, hess_smul, ← mul_assoc, sq]

end Algebra

section Regular
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {f g u : X → Plane} {s : Set X}

@[fun_prop] theorem regularOn_moment (k i j : ℕ) (hf : RegularOn f s) :
    RegularOn (fun p => moment k i j (f p)) s := by
  unfold moment
  fun_prop

@[fun_prop] theorem regularOn_hess (k : ℕ) (hf : RegularOn f s) (hg : RegularOn g s)
    (hu : RegularOn u s) : RegularOn (fun p => hess k (f p) (g p) (u p)) s := by
  unfold hess
  fun_prop

end Regular

section
variable (k i j : ℕ) (x v w : Plane)

theorem regular_moment : Regular (moment k i j : Plane → 𝓡) :=
  regularOn_moment k i j RegularOn.id

theorem moment_eq :
    moment k i j x = ∑ h ∈ Finset.range (k + 2),
      Moment.coef k i j h * x.1 ^ (2 * h - i) * x.2 ^ (k + 1 - 2 * h - j) := rfl

theorem moment_potential :
    moment k 0 0 x = (zpot 𝓡 k).eval (x.1 ^ 2 / 2, x.2) := by
  rw [moment_eq, zpot_range (k + 2) (by omega)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Moment.coef, Nat.descFactorial_zero, Nat.cast_one, mul_one, Nat.sub_zero,
    div_pow, ← pow_mul, div_mul_eq_mul_div, mul_div_assoc]

private theorem coef_succ₁ (h : ℕ) :
    Moment.coef k (i + 1) j h = Moment.coef k i j h * ((2 * h - i : ℕ) : 𝓡) := by
  rw [Moment.coef, Moment.coef, Nat.descFactorial_succ, Nat.cast_mul]
  ring

private theorem coef_succ₂ (h : ℕ) :
    Moment.coef k i (j + 1) h = Moment.coef k i j h * ((k + 1 - 2 * h - j : ℕ) : 𝓡) := by
  rw [Moment.coef, Moment.coef, Nat.descFactorial_succ, Nat.cast_mul]
  ring

theorem fderiv_moment :
    fderiv 𝓡 (moment k i j) x v =
      moment k (i + 1) j x * v.1 + moment k i (j + 1) x * v.2 := by
  rw [show (moment k i j : Plane → 𝓡) = _ from funext (moment_eq k i j),
      fderiv_terms _ (Moment.coef k i j) (fun h => 2 * h - i) (fun h => k + 1 - 2 * h - j)]
  simp only [moment_eq, Finset.sum_mul, ← Finset.sum_add_distrib, coef_succ₁, coef_succ₂,
    ← Nat.sub_sub]

theorem fderiv_potential : fderiv 𝓡 (moment k 0 0) x v = grad k x v :=
  fderiv_moment _ _ _ _ _

theorem fderiv_grad :
    fderiv 𝓡 (fun z => grad k z w) x v = hess k x v w := by
  have h (i j) : DifferentiableAt 𝓡 (moment k i j) x :=
    (regular_moment k i j).diff.differentiableAt Filter.univ_mem
  unfold grad
  rw [fderiv_fun_add ((h _ _).mul_const _) ((h _ _).mul_const _),
    fderiv_mul_const (h _ _), fderiv_mul_const (h _ _)]
  simp only [add_apply, smul_apply, fderiv_moment, smul_eq_mul, hess]
  ring

/-! A sample detecting each successive moment on the axis. -/

private theorem coef_zz :
    Moment.coef (k + 1) 0 2 0 = k + 1 := by
  norm_num [Moment.coef, zpotCoeff, Nat.descFactorial_succ]
  field_simp

private theorem coef_rr :
    Moment.coef (k + 1) 2 0 1 = -(k + 1) / 2 := by
  norm_num [Moment.coef, zpotCoeff, zonCoeff, Nat.descFactorial_succ]

theorem moment_zz (z : 𝓡) :
    moment (k + 1) 0 2 (0, z) = (k + 1) * z ^ k := by
  rw [moment_eq, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
  · simp [coef_zz]
  · intro h _ hh
    rw [zero_pow (by omega), mul_zero, zero_mul]

theorem moment_rr (z : 𝓡) :
    moment (k + 1) 2 0 (0, z) = (-(k + 1) / 2) * z ^ k := by
  rw [moment_eq, Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · simp [coef_rr]
  · intro h _ hh
    by_cases hh' : h = 0
    · simp [hh', Moment.coef]
    · rw [zero_pow (by omega), mul_zero, zero_mul]

theorem hess_axis (z : 𝓡) :
    hess (k + 1) (0, z) (1, 1) (-1, 1) = (3 * (k + 1) / 2) * z ^ k := by
  rw [hess, moment_rr, moment_zz]
  ring

end

/-! ## Bounds on moment evaluations -/

private theorem zon_small (k i : ℕ) : zonCoeff 𝓡 k i ≼ₐ 1 := by
  induction i with
  | zero => rw [zonCoeff]; ctrop
  | succ i ih => rw [zonCoeff]; ctrop [ih]

theorem coef_small (k i j h : ℕ) : Moment.coef k i j h ≼ₐ 1 := by
  have hp : zpotCoeff 𝓡 k h ≼ₐ 1 := by
    cases h with
    | zero => rw [zpotCoeff]; ctrop
    | succ h => rw [zpotCoeff]; ctrop [zon_small k h]
  have ht : 1 ≼ₐ (2 : 𝓡) ^ h := by
    ctrop [show 1 ≤ (2 : 𝓡) ^ h by exact one_le_pow₀ (by norm_num)]
  unfold Moment.coef
  ctrop [hp, ht]

theorem norm_coef (k i j h : ℕ) : ‖Moment.coef k i j h‖ ≤ 1 := by
  ctrop (mode := fine) [coef_small k i j h]

theorem norm_moment (k i j) {x : Plane} (hx : ‖x‖ ≤ 1) : ‖moment k i j x‖ ≤ 1 := by
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
  · exact zero_le_one
  intro h _
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  have hp {t : 𝓡} (ht : ‖t‖ ≤ ‖x‖) (n : ℕ) : ‖t‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (ht.trans hx)
  exact ProductBound.le_one (ProductBound.le_one (norm_coef k i j h)
    (by positivity) (hp (le_max_left _ _) _)) (by positivity) (hp (le_max_right _ _) _)

theorem norm_hess (k) {x : Plane} (hx : ‖x‖ ≤ 1) (v w : Plane) :
    ‖hess k x v w‖ ≤ ‖v‖ * ‖w‖ := by
  unfold hess
  ctrop [norm_moment k 2 0 hx, norm_moment k 0 2 hx, norm_moment k 1 1 hx]

/-!
## Independent harmonic moments on short wavelengths

Interface of the ripple lemma (Paper II A3.4). We get the conclusion even on
every prescribed set of consecutive modes (as many as the number of tests),
and with a sub-power inverse on the whole indicated range. Here `m` is
$l_{\max}-1$ in the paper notation.

We ask to be allowed to modify within one short arc. The input curve is
given in arclength; the output has the same parameter (no longer arclength).
For convenience the conclusion then applies to any oriented arclength reparametrization.
-/

def modeMin : 𝓡 := cexp (crpow clogN 0.3)

/-- The Hessian test coefficient $h_{i+2}$. -/
def test (Y : 𝓡 → Plane) (i : ℕ) (s : 𝓡) : 𝓡 :=
  hess (i + 1) (Y s) (deriv Y s) (deriv Y s)

/-- Fourier integral with *positive* sign, no length normalization. -/
def waveTest (L : 𝓡) (Y : 𝓡 → Plane) (i : ℕ) (k : 𝓡) : 𝓒 :=
  intervalIntegral 0 L fun s => test Y i s • cchar L k s

/-- Square minor on consecutive Fourier modes. -/
def testMatrix (m : ℕ) (L : 𝓡) (Y : 𝓡 → Plane) (k : 𝓡) :
    Matrix (Fin m) (Fin m) 𝓒 :=
  .of fun i j => waveTest L Y i (k + j.val)

/-- Condition number bound via a unit determinant (sharp norm). -/
def FullRank (m : ℕ) (L : 𝓡) (Y : 𝓡 → Plane) : Prop :=
  ∀ k ∈ cInt, k ∈ Icc modeMin (modeMin ^ 2) →
    ‖(testMatrix m L Y k).det‖ = 1

/-- Full rank in any oriented arclength parametrization. -/
def Ripple (m : ℕ) (L : 𝓡) (Y : 𝓡 → Plane) : Prop :=
  ∀ (l : 𝓡) (W : 𝓡 → Plane) (a : 𝓡 → 𝓡),
    0 < l → Regular W → Function.Periodic W l → (∀ s, rsq (deriv W s) = 1) →
    Regular a → (∀ s, 0 < deriv a s) → a L = a 0 + l → Y = W ∘ a →
    FullRank m l W

/-! ### Size of the frequencies -/

theorem small_exp {x : 𝓡} (h : x ≺ₐ clogN) :
    0 < cexp x ∧ clog (cexp x) = x ∧ ‖cexp x‖ = 1 := by
  have hx := exp_ok_of_arch (show x ≼ₐ clogN by ctrop [h])
  have hn := exp_ok_of_arch (show -x ≼ₐ clogN by ctrop [h])
  have hp := cexp_pos hx hn
  refine ⟨hp, clog_cexp hx hn, ?_⟩
  rw [← norm_one (α := 𝓡), norm_eq_iff_clog hp zero_lt_one,
    clog_one, clog_cexp hx hn, zero_sub]
  ctrop [h]

private theorem lt_log : crpow clogN 0.3 ≺ₐ clogN := by ctrop

theorem modeMin_pos : 0 < modeMin := (small_exp lt_log).1

theorem clog_modeMin : clog modeMin = crpow clogN 0.3 := (small_exp lt_log).2.1

theorem norm_modeMin : ‖modeMin‖ = 1 := (small_exp lt_log).2.2

theorem modeMin_big : 1 ≺ₚ modeMin := by
  rw [polyLogLT_iff_clog zero_lt_one modeMin_pos, clog_modeMin, clog_one, sub_zero]
  exact ⟨crpow_pos clogN_pos.ne' _, clog_clogN_archLT (by norm_num)⟩

end HarmonicTransfer.FreeFlightSignal

namespace HarmonicTransfer.MovingLoop

open Analysis.AsymptoticField

/-- Moment rank of the quiet centerline as implanted in the geometric plan. -/
class Tested [Scale] [MovingLoop] [Capacity] : Prop where
  rank : FreeFlightSignal.FullRank degree (len ChargingGeometry.calm) (byArc ChargingGeometry.calm)

end HarmonicTransfer.MovingLoop

end

end OAI.MathematicalPhysics.NavierStokes

module
public import OAI.NumberTheory.EllipticRank.Apex.Wind.Sector
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open MeasureTheory Set
open scoped ENNReal
variable {ι : Type} [Fintype ι]

/-- Euclidean norm (not necessarily the norm instance on `Mom`). -/
def radius (p : Mom ι) : ℝ := ‖(WithLp.toLp 2 p : EuclideanSpace ℝ (Option ι))‖

def rootTau : ℝ := Real.sqrt (2 * Real.pi)

/-- In dimension `n`, momentum density at radius one,
from Gaussian scale mixing (`Momentum`). -/
def normalizer (n : ℕ) : ℝ :=
  (∫⁻ r in Ioi (0 : ℝ),
    ENNReal.ofReal ((r / rootTau)^n *
      ((rootTau⁻¹)^n * Real.exp (-((r / rootTau)^2 / 2))))).toReal

abbrev dim (ι : Type) [Fintype ι] := Fintype.card (Option ι)

/-- Momentum density as a function of radius, off zero. -/
def dens (ι : Type) [Fintype ι] (r : ℝ) : ℝ :=
  normalizer (dim ι) / r ^ (dim ι + 1)

/-- Angular probability: the same density on the vertical-one slice.
See `Polar`, `Tilt` for other characterizations. -/
def angular (ι : Type) [Fintype ι] : Measure (Slope ι) :=
  volume.withDensity (fun x => ENNReal.ofReal (dens ι (radius (dir x))))

def Sector.mass (K : Sector ι) : ℝ := (angular ι).real K

theorem radius_sq (p : Mom ι) : radius p ^ 2 = ∑ i, p i ^ 2 := by
  simp [radius, EuclideanSpace.norm_sq_eq]

@[fun_prop] theorem continuous_radius : Continuous (radius (ι := ι)) := by
  unfold radius; fun_prop

theorem radius_nonneg (p : Mom ι) : 0 ≤ radius p := norm_nonneg _

theorem radius_smul (a : ℝ) (p : Mom ι) : radius (a • p) = |a| * radius p :=
  (norm_smul a (WithLp.toLp 2 p : EuclideanSpace ℝ _)).trans (by rw [Real.norm_eq_abs]; rfl)

theorem abs_le_radius (p : Mom ι) (i) : |p i| ≤ radius p := by
  refine le_of_sq_le_sq ?_ (radius_nonneg p)
  rw [radius_sq, sq_abs]
  exact Finset.single_le_sum (f := fun j => (p j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem one_le_radius_dir (x : Slope ι) : 1 ≤ radius (dir x) := by
  simpa using abs_le_radius (dir x) none

theorem rootTau_pos : 0 < rootTau := by unfold rootTau; positivity

theorem normalizer_nonneg (n : ℕ) : 0 ≤ normalizer n := ENNReal.toReal_nonneg

variable (ι)
theorem dens_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ dens ι r :=
  div_nonneg (normalizer_nonneg _) (pow_nonneg h _)

theorem dens_antitone {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) : dens ι t ≤ dens ι r :=
  div_le_div_of_nonneg_left (normalizer_nonneg _) (pow_pos hr _) (pow_le_pow_left₀ hr.le hrt _)

@[fun_prop] theorem measurable_dens : Measurable (dens ι) := by unfold dens; fun_prop

end OAI.NumberTheory.EllipticRank.Wind

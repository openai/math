module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EpochCarrier
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBase
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierBasic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Tag
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Hamel
meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex

/-!
# Kernel design for elliptic division

Implementation of `Ep.Pel.core`.

We partition the frequencies into shells at powers of K with very
small spacing and apply elliptic cutoff (or division) on each shell.
Use Fourier-transform kernels, truncated spatially slightly beyond
their main part. Truncation gives strict locality and allows crude
sup estimates with only a tiny power loss. Its effect in applications
will be negligible (all orders) due to frequency-side symbol bounds.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Price

open MeasureTheory Torus
open scoped ComplexConjugate

/-! ## Integral extended linearly to arbitrary functions -/

section

variable {A : Type} [MeasurableSpace A] (ν : Measure A)

structure Integral where
  read : (A → ℂ) →ₗ[ℂ] ℂ
  eq {f} : Integrable f ν → read f = ∫ x, f x ∂ν
  star_read (f) : read (fun x => conj (f x)) = conj (read f)

-- Algebraic linear extension (as for the FIO), then symmetrize.

theorem exists_integral : Nonempty (Integral ν) := by
  obtain ⟨L, hi⟩ := Hamel.exists_integral (E := ℂ) ℂ ν
  let J := (starLinearEquiv ℂ).toLinearMap ∘ₛₗ L ∘ₛₗ (starLinearEquiv ℂ).toLinearMap
  refine ⟨(2:ℂ)⁻¹ • (L + J), ?_, ?_⟩
  · intro f hf
    change 2⁻¹ * (L f + conj (L (fun x => conj (f x)))) = _
    have hf' : Integrable (fun x => conj (f x)) ν :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
    rw [hi _ hf, hi _ hf', integral_conj, starRingEnd_self_apply, ← two_mul]
    exact inv_mul_cancel_left₀ (by norm_num) _
  · intro f
    change 2⁻¹ * (L (star f) + conj (L (star (star f)))) =
      conj (2⁻¹ * (L f + conj (L (star f))))
    simp [add_comm, map_ofNat]

def extended : Integral ν := Classical.choice (exists_integral ν)

end

/-! ## Symbols -/

def bump (E : Type) [NormedAddCommGroup E] : ContDiffBump (0 : E) :=
  ⟨1/2, 1, by norm_num, by norm_num⟩

/-- Angular cutoff, optionally divided by the argument. -/
def angular : Pel → ℝ → ℝ
  | S, x => 1 - bump ℝ x
  | W, x => (1 - bump ℝ x) * x⁻¹

variable [Epoch]

/-- Shell spacing in power exponents. -/
def δ := 0.000001 * z

def level (n : ℕ) := e + n * δ

def grid := Finset.range ⌈(0.2 - e)/δ⌉₊

/-- Normalization exponent for the principal symbol (at frequency
power `m`). The gap threshold is smaller by `5*δ` than the natural
principal size. -/
def gap (m : ℝ) := -2*m + 5*δ

/-- Symbol order on the shell, including division loss. -/
def order : Pel → ℝ → ℝ
  | S, _ => 0
  | W, m => gap m

/-- Spatial kernel reach. -/
def radius (m : ℝ) := -m + 10*δ

section

variable [Cur]

def low (m : ℝ) (ξ : X 4) := bump (X 4) (K.val ^ (-m) • ξ)

/-- Principal symbol of differential operator. -/
def principal (q : Mat 4) (ξ : X 4) := - q.bil ξ ξ

def letter (b : Pel) (m : ℝ) (q : Mat 4) (ξ : X 4) : ℂ :=
  let radial := low m ξ - low (m-δ) ξ
  let argument := K.val ^ gap m * principal q ξ
  Complex.ofReal (K.val ^ order b m * (radial * angular b argument))

def box (x : X 4) (m : ℝ) := Metric.closedBall x (K.val ^ m)

def zone (m : ℝ) : Integral (volume.restrict (box 0 (radius m))) := extended _

def kernel (b : Pel) (m : ℝ) (q : Mat 4) (w : X 4) :=
  cvol 4 • ft (letter b m q) w

/-- Single shell. Integrate only on box of reach radius. -/
def slice (b : Pel) (m : ℝ) (q : Mat 4) : (X 4 → ℂ) →ₗ[ℂ] ℂ where
  toFun u := (zone m).read (u * kernel b m q)
  map_add' _ _ := by rw [add_mul, map_add]
  map_smul' _ _ := by rw [smul_mul_assoc, map_smul, RingHom.id_apply]

end

attribute [price_unfold] δ gap radius

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Build

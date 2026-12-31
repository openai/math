module

public import OAI.NumberTheory.Langlands.MGL.MatrixGroupDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Algebra.Group.Matrix

/-!
# The modulus and norm of the determinant

We package a positive multiplicative "volume" character of the units of a ring. The
instances of interest are the usual modulus for a local field and the idèlic norm for
an adèle ring. Continuity is integrated here; the deeper fact that this describes the
scaling of additive Haar measure is proved separately.
-/

@[expose] public section

open Matrix

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A continuous positive character `uvol` on units. -/
class UnitVol (R : Type) [CommRing R] [TopologicalSpace R] where
  uvol : Rˣ →* ℝ
  uvol_pos (x : Rˣ) : 0 < uvol x
  continuous_uvol : Continuous uvol

attribute [fun_prop] UnitVol.continuous_uvol
export UnitVol (uvol uvol_pos continuous_uvol)

variable {R : Type} [CommRing R] [TopologicalSpace R] [UnitVol R]

namespace MGL

variable {n : ℕ}

/-- The modulus of the determinant. -/
def detNorm : MGL n R →* ℝ := uvol.comp GeneralLinearGroup.det

variable (g : MGL n R)

theorem detNorm_pos : 0 < detNorm g := uvol_pos _

@[fun_prop]
theorem continuous_detNorm [IsTopologicalRing R] :
    Continuous (detNorm : MGL n R → ℝ) :=
  continuous_uvol.comp GeneralLinearGroup.continuous_det

/-- `nu s g` is `|det g| ^ s`. -/
def nu (s : ℂ) : MGL n R →* ℂ where
  toFun x := (detNorm x : ℂ) ^ s
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (detNorm_pos x).le (detNorm_pos y).le]

variable (s t : ℂ)

theorem nu_apply : nu s g = (detNorm g : ℂ) ^ s := rfl

@[simp]
theorem nu_zero : nu 0 g = 1 := Complex.cpow_zero _

theorem nu_add : nu (s + t) g = nu s g * nu t g :=
  Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (detNorm_pos g).ne')

@[simp]
theorem nu_ne_zero : nu s g ≠ 0 := (Group.isUnit g).map (nu s) |>.ne_zero

@[simp]
theorem nu_neg : nu (-s) g = (nu s g)⁻¹ := Complex.cpow_neg _ _

@[simp]
theorem norm_nu : ‖nu s g‖ = detNorm g ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (detNorm_pos g) _

@[fun_prop]
theorem continuous_nu [IsTopologicalRing R] : Continuous (nu s : MGL n R → ℂ) :=
  (Complex.continuous_ofReal.comp continuous_detNorm).cpow continuous_const
    (fun g ↦ Complex.ofReal_mem_slitPlane.mpr (detNorm_pos g))

end MGL
end OAI.NumberTheory.Langlands

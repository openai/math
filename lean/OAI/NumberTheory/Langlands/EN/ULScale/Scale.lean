module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Units for entropy ultralimits

We scale rates and temperatures **by dividing** by `R` and `T`. Temperatures in the
generic and all local geometries use the **same** divisor. (One can take
other scales on the generic cone via homotheties.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open scoped NNReal

/-- Basic scales for entropy ultralimits. Divide by these. -/
structure ULScale (I : Type) where
  R : I → ℝ
  T : I → ℝ
  R_pos (i) : 0 < R i
  T_pos (i) : 0 < T i

namespace ULScale

variable {I : Type} (s : ULScale I) (i : I)

/-- Distance divisor. -/
def D := s.T i * √(s.R i)

/-- Longitude divisor. -/
def L := s.T i * s.R i

/-- Height divisor. -/
def H := s.T i ^ 2 * s.R i

lemma D_pos : 0 < s.D i :=
  mul_pos (s.T_pos i) (Real.sqrt_pos.2 (s.R_pos i))

lemma L_pos : 0 < s.L i :=
  mul_pos (s.T_pos i) (s.R_pos i)

lemma H_pos : 0 < s.H i :=
  mul_pos (pow_pos (s.T_pos i) _) (s.R_pos i)

lemma T_mul_R : s.T i * s.R i = s.L i := rfl

lemma D_sq : s.D i ^ 2 = s.H i := by
  rw [D, mul_pow, Real.sq_sqrt (s.R_pos i).le, H]

lemma T_mul_L : s.T i * s.L i = s.H i := by
  rw [H, sq, mul_assoc, s.T_mul_R]

/-- Scale factor multiplying distances. -/
def distFactor : ℝ≥0 :=
  ⟨(s.D i)⁻¹, (inv_pos.2 (s.D_pos i)).le⟩

lemma distFactor_mul (x : ℝ) : s.distFactor i * x = x / s.D i := by
  rw [div_eq_inv_mul]
  rfl

end ULScale

end OAI.NumberTheory.Langlands.EN

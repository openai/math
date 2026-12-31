module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO.SO
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Two circles on angular frames

For `g : SO` the right actions are
* geodesic flow, `g * arc t`,
* rotation fixing the position, `g * phase t`.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix RealArith

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {k : ℕ∞ω}

def arcM (t : ℝ) : Mat 3 3 :=
  !![Real.cos t, 0, Real.sin t; 0, 1, 0; -Real.sin t, 0, Real.cos t]

def phaseM (t : ℝ) : Mat 3 3 :=
  !![Real.cos t, -Real.sin t, 0; Real.sin t, Real.cos t, 0; 0, 0, 1]

def rot2 (t : ℝ) : Mat 2 2 :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

private theorem arcM_zero : arcM 0 = 1 := by
  rw [arcM, Real.cos_zero, Real.sin_zero, neg_zero]
  exact one_fin_three.symm

private theorem arcM_add (s t : ℝ) : arcM (s + t) = arcM s * arcM t := by
  unfold arcM
  rw [Real.cos_add, Real.sin_add, mul_fin_three]
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul, mul_neg, sub_eq_add_neg,
    neg_add_rev, neg_zero, add_comm]

theorem transpose_three {A : Type} (a b c d e f g h i : A) :
    !![a,b,c;d,e,f;g,h,i]ᵀ = !![a,d,g;b,e,h;c,f,i] := by
  ext r s
  -- Explicit pivots for speed of kernel checking.
  fin_cases r <;> fin_cases s
  · exact Eq.refl a
  · exact Eq.refl d
  · exact Eq.refl g
  · exact Eq.refl b
  · exact Eq.refl e
  · exact Eq.refl h
  · exact Eq.refl c
  · exact Eq.refl f
  · exact Eq.refl i

private theorem arcM_neg (t : ℝ) : arcM (-t) = (arcM t)ᵀ := by
  rw [arcM, Real.cos_neg, Real.sin_neg, neg_neg]
  exact (transpose_three ..).symm

theorem arcM_good (t : ℝ) : arcM t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff,
    ← arcM_neg, ← arcM_add, add_neg_cancel, arcM_zero]
  refine ⟨rfl, ?_⟩
  rw [det_fin_three]
  let c := Real.cos t; let s := Real.sin t
  change c*1*c - c*0*0 - 0*0*c + 0*0*(-s) + s*0*0 - s*1*(-s) = 1
  rarith [Real.sin_sq_add_cos_sq t]

/-- Right rotation generating geodesic flow. -/
def arc (t : ℝ) : SO := ⟨arcM t, arcM_good t⟩

theorem arc_add (s t : ℝ) : arc (s + t) = arc s * arc t := Subtype.ext (arcM_add s t)

theorem arc_zero : arc 0 = 1 := Subtype.ext arcM_zero

theorem arc_neg (t : ℝ) : arc (-t) = (arc t)⁻¹ := Subtype.ext (arcM_neg t)

theorem contDiff_arc : ContDiff ℝ k (fun t => (arc t).1) := by
  rw [contDiff_matrix]
  intro i j
  fin_cases i <;> fin_cases j
  · exact Real.contDiff_cos
  · exact contDiff_const (c := (0 : ℝ))
  · exact Real.contDiff_sin
  · exact contDiff_const (c := (0 : ℝ))
  · exact contDiff_const (c := (1 : ℝ))
  · exact contDiff_const (c := (0 : ℝ))
  · exact Real.contDiff_sin.neg
  · exact contDiff_const (c := (0 : ℝ))
  · exact Real.contDiff_cos

theorem continuous_arc : Continuous arc :=
  continuous_induced_rng.mpr (contDiff_arc (k := 1)).continuous

private theorem phaseM_zero : phaseM 0 = 1 := by
  rw [phaseM, Real.cos_zero, Real.sin_zero, neg_zero]
  exact one_fin_three.symm

private theorem phaseM_add (s t : ℝ) : phaseM (s + t) = phaseM s * phaseM t := by
  unfold phaseM
  rw [Real.cos_add, Real.sin_add, mul_fin_three]
  simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul, neg_mul, mul_neg, sub_eq_add_neg,
    neg_add_rev, neg_zero, add_comm]

private theorem phaseM_neg (t : ℝ) : phaseM (-t) = (phaseM t)ᵀ := by
  rw [phaseM, Real.cos_neg, Real.sin_neg, neg_neg]
  exact (transpose_three ..).symm

theorem phaseM_good (t : ℝ) : phaseM t ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff,
    ← phaseM_neg, ← phaseM_add, add_neg_cancel, phaseM_zero]
  refine ⟨rfl, ?_⟩
  rw [det_fin_three]
  let c := Real.cos t; let s := Real.sin t
  change c*c*1 - c*0*0 - (-s)*s*1 + (-s)*0*0 + 0*s*0 - 0*c*0 = 1
  rarith [Real.sin_sq_add_cos_sq t]

/-- Right rotation in the tangent frame. -/
def phase (t : ℝ) : SO := ⟨phaseM t, phaseM_good t⟩

theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := Subtype.ext (phaseM_add s t)

theorem phase_zero : phase 0 = 1 := Subtype.ext phaseM_zero

theorem phase_neg (t : ℝ) : phase (-t) = (phase t)⁻¹ := Subtype.ext (phaseM_neg t)

theorem contDiff_phase : ContDiff ℝ k (fun t => (phase t).1) := by
  rw [contDiff_matrix]
  intro i j
  fin_cases i <;> fin_cases j
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin.neg
  · exact contDiff_const (c := (0 : ℝ))
  · exact Real.contDiff_sin
  · exact Real.contDiff_cos
  · exact contDiff_const (c := (0 : ℝ))
  · exact contDiff_const (c := (0 : ℝ))
  · exact contDiff_const (c := (0 : ℝ))
  · exact contDiff_const (c := (1 : ℝ))

theorem continuous_phase : Continuous phase :=
  continuous_induced_rng.mpr (contDiff_phase (k := 1)).continuous

theorem arc_ang (g : SO) (t : ℝ) :
    ang (g * arc t) = Real.cos t • ang g + Real.sin t • g.1.col 0 := by
  funext i
  change (g.1 * (arc t).1) i 2 = _
  rw [mul_apply, Fin.sum_univ_three]
  change g.1 i 0 * Real.sin t + g.1 i 1 * 0 + g.1 i 2 * Real.cos t =
    Real.cos t * g.1 i 2 + Real.sin t * g.1 i 0
  rarith

theorem arc_dir (g : SO) (t : ℝ) :
    (g * arc t).1.col 0 = Real.cos t • g.1.col 0 - Real.sin t • ang g := by
  funext i
  change (g.1 * (arc t).1) i 0 = _
  rw [mul_apply, Fin.sum_univ_three]
  change g.1 i 0 * Real.cos t + g.1 i 1 * 0 + g.1 i 2 * (-Real.sin t) =
    Real.cos t * g.1 i 0 - Real.sin t * g.1 i 2
  rarith

theorem arc_perp (g : SO) (t : ℝ) : (g * arc t).1.col 1 = g.1.col 1 := by
  funext i
  change (g.1 * (arc t).1) i 1 = _
  rw [mul_apply, Fin.sum_univ_three]
  change g.1 i 0 * 0 + g.1 i 1 * 1 + g.1 i 2 * 0 = g.1 i 1
  rarith

theorem phase_ang (g : SO) (t : ℝ) : ang (g * phase t) = ang g := by
  funext i
  change (g.1 * (phase t).1) i 2 = _
  rw [mul_apply, Fin.sum_univ_three]
  change g.1 i 0 * 0 + g.1 i 1 * 0 + g.1 i 2 * 1 = g.1 i 2
  rarith

theorem phase_up (g : SO) (t : ℝ) : up (g * phase t) = up g * rot2 t := by
  ext i j
  change (g.1 * (phase t).1) i j.castSucc = _
  rw [mul_apply, mul_apply, Fin.sum_univ_three, Fin.sum_univ_two,
    show (phase t).val 2 j.castSucc = 0 by fin_cases j <;> rfl,
    mul_zero, add_zero]
  fin_cases j <;> rfl

theorem rot2_pi : rot2 Real.pi = -1 := by
  rw [rot2, Real.cos_pi, Real.sin_pi, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · exact neg_zero.symm
  · exact neg_zero.symm
  · rfl

theorem phase_up_pi (g : SO) : up (g * phase Real.pi) = -up g := by
  rw [phase_up, rot2_pi, Matrix.mul_neg, Matrix.mul_one]

theorem phase_pi_sq : phase Real.pi * phase Real.pi = 1 := by
  rw [← phase_add, ← two_mul]
  apply Subtype.ext
  change phaseM _ = 1
  rw [phaseM, Real.cos_two_pi, Real.sin_two_pi, neg_zero]
  exact one_fin_three.symm

theorem hasDerivAt_ang_arc (g : SO) (t : ℝ) :
    HasDerivAt (fun s => ang (g * arc s)) ((g * arc t).1.col 0) t := by
  simp only [arc_ang, arc_dir, sub_eq_add_neg, ← neg_smul]
  rw [add_comm (Real.cos t • g.1.col 0)]
  exact ((Real.hasDerivAt_cos t).smul_const _).add ((Real.hasDerivAt_sin t).smul_const _)

theorem hasDerivAt_dir_arc (g : SO) (t : ℝ) :
    HasDerivAt (fun s => (g * arc s).1.col 0) (-ang (g * arc t)) t := by
  simp only [arc_dir, arc_ang]
  rw [neg_add_rev, ← neg_smul, ← sub_eq_add_neg]
  exact ((Real.hasDerivAt_cos t).smul_const _).sub ((Real.hasDerivAt_sin t).smul_const _)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sphere.SO

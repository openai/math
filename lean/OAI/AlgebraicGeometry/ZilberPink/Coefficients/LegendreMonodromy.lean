module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreData
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.FixedPart

/-!
# Monodromy moving the fixed line of a transvection
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Groups

variable {H : Hall}

@[expose] public def HasTransvection (V : ArithmeticSystem 2 H Ix) : Prop :=
  ∃ s t e, let M := (V.shift s t e).val.map (algebraMap ℚ ℂ)
    M ≠ 1 ∧ (M - 1)^2 = 0

lemma jordan_basis {N : Sq}
    (nn : N ≠ 0) (ns : N^2 = 0) (r : IsRationalPoint ℚ N) :
    ∃ g : GL Ix ℂ,
      ((1 + N) *ᵥ g.val.col 0 = g.val.col 0) ∧
      ((1 + N) *ᵥ g.val.col 1 = g.val.col 1 + g.val.col 0) ∧
      IsRationalPoint ℚ (g.val.col 0) := by
  obtain ⟨j,hj⟩ : ∃ j, N.col j ≠ 0 := by
    by_contra! h
    exact nn (Matrix.ext_col h)
  let v := N.col j
  let w : Ix → ℂ := Pi.single j 1
  have nv : N *ᵥ v = 0 := by
    rw [sq] at ns
    exact congrArg (·.col j) ns
  have nw : N *ᵥ w = v := mulVec_single_one ..
  let G : Sq := of fun i => ![v i, w i]
  have u : IsUnit G := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit, linearIndependent_fin2]
    change w ≠ 0 ∧ ∀ a : ℂ, a • w ≠ v
    refine ⟨by simp [w], fun a he => ?_⟩
    rw [← he, mulVec_smul, nw] at nv
    obtain rfl := (smul_eq_zero.mp nv).resolve_right hj
    exact hj (he.symm.trans (zero_smul ..))
  refine ⟨u.unit,?_,?_,?_⟩
  · rw [add_mulVec, one_mulVec]
    exact add_eq_left.mpr nv
  · rw [add_mulVec, one_mulVec]
    exact congrArg (w + ·) nw
  · exact isRationalPoint_pi_iff.mpr fun i => isRationalPoint_matrix_iff.mp r i j

lemma outside {g : GL Ix ℂ} {M : Sq}
    (h : M *ᵥ g.val.col 0 ∉ ℂ ∙ (g.val.col 0)) :
    ((g⁻¹).val * M * g.val) 1 0 ≠ 0 := by
  let B := (g⁻¹).val * M * g.val
  have e : g.val * B = M * g.val := by
    simp [B, ← mul_assoc]
  intro n
  change B 1 0 = 0 at n
  apply h
  change (M * g.val).col 0 ∈ _
  rw [← e]
  apply Submodule.mem_span_singleton.mpr
  use B 0 0
  funext i
  simp [mul_apply, Fin.sum_univ_two, n, mul_comm]

lemma standard {g : GL Ix ℂ} {M : Sq}
    (h : M *ᵥ g.val.col 0 = g.val.col 0)
    (k : M *ᵥ g.val.col 1 = g.val.col 1 + g.val.col 0) :
    (g⁻¹).val * M * g.val = !![1,1;0,1] := by
  apply g.mul_right_inj.mp
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  apply Matrix.ext_col
  intro j
  change M *ᵥ g.val.col j = _
  rcases (show j = 0 ∨ j = 1 from by fin_cases j <;> decide) with rfl | rfl
  · rw [h]
    funext i
    simp [mul_apply, Fin.sum_univ_two]
  · rw [k, add_comm]
    funext i
    simp [mul_apply, Fin.sum_univ_two]

public lemma cross [Resolution] {V : Coeff H Ix} (h : V.Good) (m : HasTransvection V.toArithmeticSystem) :
    HasTransverseShifts V.toArithmeticSystem := by
  obtain ⟨s,t,e,ne,nilp⟩ := m
  let M := (V.shift s t e).val.map (algebraMap ℚ ℂ)
  have r : IsRationalPoint ℚ (M - 1) := by
    have eq : M - 1 = ((V.shift s t e).val - 1).map (algebraMap ℚ ℂ) := by
      simp [M, Matrix.map_sub]
    rw [eq]
    apply isRationalPoint_matrix_iff.mpr
    intro i j σ hσ
    exact hσ _
  obtain ⟨g,a,b,r⟩ := jordan_basis (N := M - 1) (sub_ne_zero.mpr ne) nilp r
  rw [add_sub_cancel] at a b
  refine ⟨g,⟨s,t,e,standard a b⟩,?_⟩
  have hv := (Matrix.linearIndependent_cols_of_isUnit g.isUnit).ne_zero 0
  obtain ⟨x,y,d,move⟩ := jordan h hv r e a b
  exact ⟨x,y,d,outside move⟩

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

module

public import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreMonodromy
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.CuspMeridians
import OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreLogSolution

/-!
# A nonidentity unipotent at zero
-/

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Matrix

open Filter
open scoped _root_.Topology Matrix.Norms.Operator

private lemma unip {A M N : Sq}
    (n : N ≠ 0) (s : N * N = 0)
    (u : IsUnit A) (e : A * M = (1+N) * A) :
    M ≠ 1 ∧ (M-1)^2 = 0 := by
  have d : A * (M-1) = N * A := by
    rw [mul_sub,e,add_mul,mul_one,one_mul,add_sub_cancel_left]
  constructor
  · rintro rfl
    exact n (u.mul_left_inj.mp (by rw [← d,sub_self,mul_zero,zero_mul]))
  · apply u.mul_right_inj.mp
    rw [sq, ← mul_assoc, d, mul_assoc, d, ← mul_assoc, s, zero_mul, mul_zero]

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]

public lemma IsLegendre.hasTransvection {X : Panel 2 (line E).H Ix} (h : IsLegendre X) :
    HasTransvection X.toArithmeticSystem := by
  obtain ⟨a,M,m,e⟩ := meridian X 0
  simp_rw [zero_add] at e
  obtain ⟨N,C,G,ns,nz,_,f⟩ := (h.equation m.cont).log analyticAt_id e
  let A := (C⁻¹).val
  have v : ∀ᶠ z in high, A * (X.P (a z)).val = (1 + z • N) * G (q z) := by
    simp only [Function.comp_apply] at f
    filter_upwards [f] with z fz
    rw [fz, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨z,v0,v1,l⟩ := (v.and ((high_step.eventually v).and m.loc)).exists
  refine ⟨_,_,l,unip (nz.mpr (by simp [den])) ns (C⁻¹).isUnit ?_⟩
  apply (X.P (a z)).mul_left_inj.mp
  have p := congrArg Units.val (X.P_eq _ _ l)
  change _ = ((X.shift _ _ l).val.map (algebraMap ℚ ℂ)) * _ at p
  rw [mul_assoc, ← p, v1, show q (z+1) = q z from q_step z, mul_assoc, v0, ← mul_assoc (1 + N)]
  congr 1
  rw [add_smul,one_smul,add_mul,one_mul,mul_add,mul_one,Matrix.mul_smul,ns,
    smul_zero,add_zero,add_assoc]

end OAI.AlgebraicGeometry.ZilberPink.Coefficients.LegendreFamily

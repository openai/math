module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static.Profiles
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Differential of the inverse radius on both sides of infinity
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

set_option autoImplicit false

public section

noncomputable section
open scoped RealArith

open Raw

private lemma radial {p v : V 4} {m : ℝ} {f : V 4 → ℝ} {df dy : ℝ}
    (hy : DA p v Far.y dy) (hf : DA p v f df) (hne : f p - 2*m * Far.y p ≠ 0) :
    let F := fun q => f q + 2*m * Far.y q * Real.log (f q - 2*m * Far.y q)
    ∃ d, DA p v F d ∧
      dy * F p - Far.y p * d =
        (dy * f p - Far.y p * df) * f p / (f p - 2*m * Far.y p)
          - dy * (2*m * Far.y p) := by
  have ha := (DA.const (2*m)).mul hy
  refine ⟨_, hf.add (ha.mul ((hf.sub ha).unary (Real.hasDerivAt_log hne))), ?_⟩
  field_simp
  rarith

lemma Zone.d_y_div_L {m : ℝ} {p : V 4} (hp : Zone m p) (v : V 4) :
    fderiv ℝ (fun q => Far.y q / L m q) p v =
      (1 - 2*m * (Far.y p / L m p)) *
        ((Far.y p / L m p)^2 / 2 * fderiv ℝ (ret m ∘ sp) p v +
         fderiv ℝ Far.y p v / ((1 - 2*m * Far.y p) * (L m p)^2)) := by
  let dy := fderiv ℝ Far.y p v
  let dl := fderiv ℝ (L m) p v
  let du := fderiv ℝ (ret m ∘ sp) p v
  have hy : DA p v Far.y dy := DA.ofDiff (da_y hp.sp_ne v).diff v
  have hl : DA p v (L m) dl := DA.ofCd hp.L_smooth.cd v
  have hu : DA p v (ret m ∘ sp) du := DA.ofDiff (hp.outer.da_U v).diff v
  obtain ⟨_,h,j⟩ := radial hy hl hp.L_gap.ne'
  obtain ⟨_,k,u⟩ := radial hy (DA.const 1) hp.H_unit.ne'
  dsimp only at j u
  rw [h.unique (k.sub ((hy.mul hu).div_const 2))
    (hp.eventually.mono fun _ hq => hq.L_eqn), hp.L_eqn] at j
  simp only [Function.comp_apply] at j
  have a : (dy * L m p - Far.y p * dl) * L m p / (L m p - 2*m * Far.y p)
      = dy / (1 - 2*m * Far.y p) + Far.y p ^ 2 / 2 * du := by
    rarith [j,u]
  rw [(hy.div hl hp.L_pos.ne').eq, ← mul_div_assoc, one_sub_div hp.L_pos.ne',
    div_mul_eq_mul_div, div_pow, ← div_div]
  rw [div_eq_iff hp.L_gap.ne'] at a
  rw [eq_div_iff hp.L_pos.ne', div_mul_eq_mul_div, a]
  dsimp only [dy, du]
  rarith

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Static

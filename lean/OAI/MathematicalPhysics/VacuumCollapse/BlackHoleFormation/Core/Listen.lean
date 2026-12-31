module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.SphereListen
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Step calculus on a smooth sheet
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Listen

set_option autoImplicit false
public section
noncomputable section

open scoped Extensions.Matrix

open SmoothBranching.Geometry SmoothBranching.Bichar Listen Set
open scoped ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

variable {g : Met} {h : Sheet}

open SmoothBranching

/-- Step and contact multiplier, jointly in start time, angle and end time. -/
lemma cd_step (hv : h.Valid g) {k : ℕ} (hk : 1 ≤ k) (hr : h.Reg k)
    (hc : ∀ s x, ContDiffAt ℝ (k+1 : ℕ) g (h.pt s x))
    (s : ℝ) {x : V 3} (hx : rad x = 1) (t : ℝ) :
    ContDiffAt ℝ k (Sheet.tri (h.step g)) (s,x,t) ∧
    ContDiffAt ℝ k (Sheet.tri (h.m g)) (s,x,t) := by
  let f : Sheet.StepArg → _ := fun v => (v.1, h.phase v.1 v.2.1, v.2.2)
  have ha : ContDiffAt ℝ k f (s,x,t) :=
    contDiffAt_fst.prodMk (((hr.phase s hx).comp (s,x,t)
      (contDiffAt_fst.prodMk contDiffAt_snd.fst)).prodMk contDiffAt_snd.snd)
  have hl := hv.lives s x t
  have hb : ContDiffAt ℝ k (inputs (ray g)) (s, h.phase s x, t) := by
    apply hl.cd (by exact_mod_cast hk) (by simp)
    intro u _
    change ContDiffAt ℝ _ g (tx u (pRay g s (h.phase s x) u).1)
    rw [hv.invariant, ← Nat.cast_add_one]
    exact hc u _
  have hn : (pRay g s (h.phase s x) t).1 ≠ 0 := by
    rw [hv.invariant]
    exact hv.raw.phase_ne _ _
  have hp := (hl.p_cd hb).comp (f := f) (s,x,t) ha
  exact ⟨(contDiffAt_angle hn).comp (s,x,t) hp.fst,
    (hl.mult_cd hb).comp (f := f) (s,x,t) ha⟩

variable [Sheet.RayAPI]

lemma cost_formula (hv : h.Valid g) (s t : ℝ) (x : V 3) :
    cost g h s t x = Real.log (h.m g s x t) + Real.log (h.facing s x) -
      Real.log (h.facing t (h.step g s x t)) := by
  have hm := (hv.raw.m_pos s x t).ne'
  have hf := hv.facing_ne s x
  rw [cost, Real.log_div (mul_ne_zero hm hf) (hv.facing_ne _ _), Real.log_mul hm hf]

lemma cost_add (hv : h.Valid g) (s t u : ℝ) (x : V 3) :
    cost g h s u x = cost g h s t x + cost g h t u (h.step g s x t) := by
  simp only [cost_formula hv]
  rw [hv.raw.m_comp s x t u,
    Real.log_mul (hv.raw.m_pos ..).ne' (hv.raw.m_pos ..).ne', hv.raw.step_comp]
  abel

lemma cost_self (hv : h.Valid g) (s : ℝ) {x : V 3} (hx : rad x = 1) :
    cost g h s s x = 0 := by
  rw [cost_formula hv, hv.raw.m_self, Real.log_one, zero_add,
    hv.raw.step_self, angle_eq hx, sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Core.Listen

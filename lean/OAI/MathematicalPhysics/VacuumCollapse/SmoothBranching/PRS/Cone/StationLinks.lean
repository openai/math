module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Engine.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.StationPlot
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts

/-!
# Season at uncapped stations

Linking the whole-cylinder criterion for stations to the tests for the
weighted engine, for use at ends with trivial weight.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

set_option autoImplicit false

public section

open scoped VacuumCollapse.Extensions.Matrix

open Engine Render Cyl
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut Render.SystemCache

lemma Engine.TwistDense.of_joint {c : Mode} {p : ℕ} {y : Seed} {P : Pattern}
    (h : JointDense c p (stationed y)) (hα : c.α = 2) (he : stressOp y = 0)
    (hg : P.g = y.1) (hb : P.b = canonical y.1) (hΩ : P.Ω.val = 1)
    (hs : P.gas = Gas.dStressSeed y) :
    TwistDense c p P := by
  intro z f ht hm ε hε
  obtain ⟨x, hx, hx', hL⟩ := h z f ht hm ε hε
  refine ⟨x, hx, hx', fun i => ?_⟩
  obtain ⟨_, hcap⟩ := hx' i 0
  have hc : Cap c.α (x i).2.1 := hcap.2.1.1
  rw [hα] at hc
  have hz := hc.eq_zero_two hcap.2.1.2.isCd.at_zero
  have eq : P.L (x i) = linOp (stationed y) (x i) := by
    simp only [Pattern.L, hg, hb, hΩ, hs, inv_one, one_smul,
      linOp, stationed, stressLin, driver, hz, he, sub_zero,
      (divert_linear _).zero, (divertLin_linear_right _ _).map_zero, add_zero]
    rw [add_sub_right_comm]
  rw [eq]
  exact hL i

theorem VacGood.season [StationAPI] [BridgeAPI] {M p : ℕ} {g : Tensor}
    (h : VacGood M coreLevel p g) (hM : coreLevel ≤ M) (k : ℕ) :
    Season (vacMode 2) p k (Pattern.vac g (canonical g) (Weight.ofPerm 0)) := by
  have hp := h.plot hM le_rfl
  apply Season.vac
  · have hb := (StationAPI.baseline_plot hp).1.loops
    rw [Weight.omega_ofPerm_zero]
    exact h.loops.prod (hb.snd.snd.prod .zero)
  · refine .of_joint hp.jointDense rfl (by rw [stressOp_vac, h.vac]) rfl rfl
      Weight.val_ofPerm_zero ?_
    funext x
    change 0 = _
    simp

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Core
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Dilation of gas transport and stress

The normalized transport operator respects dilation without regularity
assumptions. Thus so does its formal linearization. Also, in any
background with uniqueness, the existence of solutions implies that
the raw solution selectors also respect dilation (e.g. for the
pair `output`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl
open scoped ContDiff Topology
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

variable {a : ℝ}

theorem jet_dilate (ha : 0 ≤ a) (g : Bichar.Met) (x) :
    jet (dilate a g) x = jet g (a • x) :=
  funext fun i => congrFun (rpd_dilate i g ha) x

private theorem light_dilation_deriv (ha : a ≠ 0) (U : Light) (x p v w) :
    fderiv ℝ (Function.uncurry (dilate a U)) (x, p) (v, w) =
      fderiv ℝ (Function.uncurry U) (a • x, p) (a • v, w) := by
  let L := (Units.mk0 a ha • ContinuousLinearEquiv.refl ℝ (V 4)).prodCongr
    (ContinuousLinearEquiv.refl ℝ (V 3))
  rw [show Function.uncurry (dilate a U) = Function.uncurry U ∘ L from rfl,
    L.comp_right_fderiv]; rfl

theorem dilate_transport (ha : 0 < a) (g : Bichar.Met) (U : Light) :
    dilate a (transport g U) = transport (dilate a g) (dilate a U) := by
  funext x p
  rw [dilate_apply, transport, transport, light_dilation_deriv ha.ne',
    jet_dilate ha.le, rad_smul, abs_of_pos ha, dir_smul ha, mul_smul]
  rfl

theorem dilate_met (a : ℝ) (g : Tensor) :
    dilate a (met g) = met (dilate a g) := rfl

theorem dilate_transport_apply (ha : 0 < a) (g : Tensor) (U : Light) (x p) :
    transport (met (dilate a g)) (dilate a U) x p = transport (met g) U (a • x) p := by
  rw [← dilate_met, ← dilate_transport ha, dilate_apply]

theorem dilate_puncture {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (ha : a ≠ 0) (f : V n → E) :
    dilate a (puncture f) = puncture (dilate a f) := by
  funext x
  simp [dilate_apply, puncture, Set.indicator, ha]

theorem dilate_dForce (ha : 0 < a) (g : Tensor) (U : Light) (h : Tensor) :
    dilate a (dForceLight g U h) = dForceLight (dilate a g) (dilate a U) (dilate a h) := by
  rw [dForceLight, dForceLight, dilate_puncture ha.ne']
  simp only [← map_smul, ← map_add, dilate_transport_apply ha]
  rfl

theorem dilate_stressOf (ha : a ≠ 0) (g : Tensor) (U : Light) :
    dilate a (stressOf g U) = stressOf (dilate a g) (dilate a U) :=
  dilate_puncture ha _

theorem dilate_dStressOf (ha : a ≠ 0) (g : Tensor) (U : Light) (h : Tensor) (v : Light) :
    dilate a (dStressOf g U h v) =
      dStressOf (dilate a g) (dilate a U) (dilate a h) (dilate a v) :=
  dilate_puncture ha _

/-! ### Solutions -/

variable {g : Tensor} {B : Launch} {F U : Light}

protected theorem SolWith.dilate (h : SolWith g B F U) (ha : 0 < a) :
    SolWith (dilate a g) (dilate a B) (dilate a F) (dilate a U) where
  reg := h.reg.imp fun _ h => PhaseBall.dilate h ha
  trace y := by rw [dilate_apply, ← tx_smul, mul_zero, h.trace, dilate_apply]
  forced x p hx hp := (dilate_transport_apply ha ..).trans
    (h.forced _ _ (smul_ne_zero ha.ne' hx) hp)

theorem dilate_solveWith (ha : 0 < a) (ex : ∃! U, SolWith g B F U) :
    dilate a (solveWith g B F) =
      solveWith (dilate a g) (dilate a B) (dilate a F) := by
  have h := solveWith_spec ex.exists
  have v := solveWith_spec ⟨_, h.dilate ha⟩
  have w := v.dilate (inv_pos.mpr ha)
  simp only [← dilate_mul, inv_mul_cancel₀ ha.ne', dilate_one] at w
  rw [ex.unique h w, ← dilate_mul, mul_inv_cancel₀ ha.ne', dilate_one]

theorem dilate_light (ha : 0 < a) (ex : ∃! U, Sol g B U) :
    dilate a (light g B) = light (dilate a g) (dilate a B) := by
  rw [light, dilate_solveWith ha ex, map_zero, light]

theorem dilate_dLight (ha : 0 < a) (ex : ∃! U, Sol g B U)
    {b : Launch} {h : Tensor} (dex : ∃! v, SolWith g b (dForceLight g (light g B) h) v) :
    dilate a (dLight g B h b) =
      dLight (dilate a g) (dilate a B) (dilate a h) (dilate a b) := by
  rw [dLight, dilate_solveWith ha dex, dilate_dForce ha, dilate_light ha ex, dLight]

theorem dilate_input (a ℓ) (B) : dilate a (input ℓ B) = input ℓ (dilate a B) := by
  unfold input; split <;> rfl

theorem dilate_dInput (a ℓ) (B b) :
    dilate a (dInput ℓ B b) = dInput ℓ (dilate a B) (dilate a b) := by
  unfold dInput; split <;> rfl

variable {d e : Seed} {ℓ : ℕ}

theorem dilate_output (ha : 0 < a) (ex : ∃! U, Sol d.1 (input ℓ d.2) U) :
    dilate a (output ℓ d) = output ℓ (dilate a d) := by
  unfold output stressField
  apply Prod.ext <;> simp only [dilate_fst, dilate_snd, dilate_stressOf ha.ne',
    dilate_light ha ex, dilate_input]

theorem dilate_dOutput (ha : 0 < a) (ex : ∃! U, Sol d.1 (input ℓ d.2) U)
    (dex : ∃! v, SolWith d.1 (dInput ℓ d.2 e.2) (dForceLight d.1 (light d.1 (input ℓ d.2)) e.1) v) :
    dilate a (dOutput ℓ d e) = dOutput ℓ (dilate a d) (dilate a e) := by
  unfold dOutput dStress
  apply Prod.ext <;> simp only [dilate_fst, dilate_snd, dilate_dStressOf ha.ne',
    dilate_dLight ha ex dex, dilate_light ha ex, dilate_input, dilate_dInput]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas

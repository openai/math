import OAI.Geometry.ExoticSphere.AnnularWords.TorusSheets
import OAI.Geometry.ExoticSphere.VertexCharge.PhaseShift
import OAI.Geometry.ExoticSphere.VertexCharge.TorusClasses

/-!
The vacuum phase changes by the specified cohomology class on an elementary slot.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
namespace VertexCharge
open AnnularWords AnnularWords.TorusSheets Skein.EnhancedSewing OAI.Topology.HermitianLine
  OAI.Topology.HermitianLine.Hc
open Manifold.Gluing
open Set Filter Function

local instance : T2Space cylinder.X := inferInstanceAs (T2Space TorusBand)

lemma veil_phase (n : ℤ) : IsPhase (twistPhase n) (torusBandPhaseClass.symm n) := by
  have ct : Continuous (twistPhase n) := twistPhase_continuous n
  have h : twistPhase n =ᶠ[cocompact TorusBand] 1 :=
    (show ∀ᶠ z in cocompact TorusBand, z ∉ TorusSheets.center from
      center_compact.compl_mem_cocompact).mono fun _ hz => twistPhase_far n hz
  have p := phase_spec (twistPhase n) ct h
  have e : torusBandPhaseClass (Hc.phase (twistPhase n) ct h) = n := by
    apply bandSuspensionPhaseClass_eq (1, 1) p (b := fun w : Band => tau n * TorusSheets.ramp w.val)
      (continuous_const.mul (TorusSheets.ramp_continuous.comp continuous_subtype_val))
    · intro w
      change Circle.exp (n * (2 * Real.pi) * TorusSheets.ramp w.val) =
        Circle.exp (2 * Real.pi * TorusSheets.ramp w.val) ^ n
      rw [mul_assoc, ← zsmul_eq_mul, Circle.exp_zsmul]
    · filter_upwards [eventually_le_atBot (⟨-1/4, by constructor <;> norm_num⟩ : Band)]
        with w hw
      rw [ramp_left hw, mul_zero]
      rfl
    · filter_upwards [eventually_ge_atTop (⟨1/4, by constructor <;> norm_num⟩ : Band)]
        with w hw
      rw [ramp_right hw, mul_one]
  rwa [show torusBandPhaseClass.symm n = Hc.phase (twistPhase n) ct h from
    torusBandPhaseClass.injective ((torusBandPhaseClass.apply_symm_apply _).trans e.symm)]

lemma vacuum_phaseShift (M : Models) (n : ℤ) :
    PhaseShift (M.empty .lifted) (twistedVacuum M n) (torusBandPhaseClass.symm n) :=
  ⟨rfl, by
    change IsPhase (X := cylinder.X) (twistPhase n / (1 : cylinder.X → Circle))
      (torusBandPhaseClass.symm n)
    rw [div_one]
    exact veil_phase n⟩

end VertexCharge

end

end OAI.Geometry.ExoticSphere

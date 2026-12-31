module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionPowerSync
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.FreezeDef
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.FIOLength
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.WaveReg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierLPDefs
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# The frequency length
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.Matrix Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.Micro Reduction

variable {Y : Mfd 3} [Pack Y] (a : Auxiliary Y)

lemma lengthOK : LengthOK Y a.length where
  pos _ h := eucl_pos (a.ξ_ne _ h)
  even _ _ _ := by simp only [length, a.ξ_neg, eucl_neg]
  per _ _ x k := by simp only [length, a.ξ_per x k]
  hom _ _ _ _ ht := by simp only [length, a.ξ_smul, eucl_smul, abs_of_pos ht]
  smooth z h := (cd_eucl (a.ξ_ne _ h)).comp (f := Function.uncurry a.ξ) z a.ξ_cd.contDiffAt
  sync _ _ _ h _ := a.length_jump (h.mono Rad.core.lt_one.le)

open SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf

lemma quadraticLength {J : Type} [Fintype J] {X : Indices} (s : Sys J X)
    (hs : s.length = a.length) : QuadraticLength s := by
  let i := fun y => (a.F y)⁻¹
  let g := fun y => i y * (i y)ᵀ
  have ci : ContDiff ℝ ∞ i := a.F_cd.matrix_inv (fun y => (a.F_pos y).ne')
  have hg : Macro (fun _ => g) := by
    refine RF.macro_of_fixed ((ci.matrix_mul ci.matrix_transpose).comp contDiff_snd)
      ?_ 0 (fun _ _ _ _ _ => rfl)
    intro _ y k
    simp only [g, i, a.F_per y k]
  refine ⟨g, fun y => (hg.jet (0,y)).val, .of_forall ?_⟩
  intro _ y ξ
  rw [hs]
  change eucl ((i y)ᵀ *ᵥ ξ) = _
  unfold g
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  simp only [eucl, dotProduct, pow_two]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary

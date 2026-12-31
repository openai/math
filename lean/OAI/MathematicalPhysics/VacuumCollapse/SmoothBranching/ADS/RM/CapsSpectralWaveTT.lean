module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpectralJoint
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.TT.CommonEmptyTTDec

/-!
# Bridge from tensor spectral multipliers to free waves

Spatial joint eigenspaces and reflections in smooth function variables (`TT.Both`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Micro
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Put a tensor into a single sign of the wave bundle. -/
def lightIn (s : Sense) : CM 3 →ₗ[ℂ] Arr WaveIx where
  toFun M i := if s = i.1 then M i.2.1 i.2.2 else 0
  map_add' M N := by ext; simp; split <;> simp
  map_smul' z M := by ext; simp

lemma lightIn_apply (s : Sense) (M : CM 3) (i : WaveIx) :
    lightIn s M i = if s = i.1 then M i.2.1 i.2.2 else 0 := rfl

/-- Coefficient sequence in a single sign of the wave bundle. -/
def lightCoeff (s : Sense) : (S3 → CM 3) →ₗ[ℂ] SField WaveIx :=
  scoeff.comp ((lightIn s).compLeft _)

lemma lightCoeff_apply (s : Sense) (f : S3 → CM 3) :
    lightCoeff s f = scoeff (fun x => lightIn s (f x)) := rfl

class WaveTTAPI : Prop where
  jointProj_fixed (s m k) (x : SField WaveIx) :
    jointProj s m k x = x ↔ ∃ f, TT.Both m k f ∧ lightCoeff s f = x
  sreflectWave_lightCoeff (s) {f : S3 → CM 3} (hf : Continuous f) :
    sreflectWave .wall (lightCoeff s f) = lightCoeff s (TT.mirror f)
  sreflectWave_inversion {s m k x} (h : jointProj s m k x = x) :
    sreflectWave .inversion x = ((-1 : ℂ)^m) • sreflectWave .wall x

export WaveTTAPI (jointProj_fixed sreflectWave_lightCoeff sreflectWave_inversion)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

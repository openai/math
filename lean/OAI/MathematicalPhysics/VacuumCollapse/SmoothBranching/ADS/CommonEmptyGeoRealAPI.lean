module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Hyp.CommonEmptyGeoHypAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyRotation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Cal.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Cylinder frames and ambient geometry

Interface between the local calculus formulas of `Hyp` and the
global cylinder. In particular we match the cylinder frames.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Cal

instance : Circle ℝ := ⟨Real.cos, Real.sin⟩

theorem cos_real : Circle.cos = Real.cos := rfl
theorem sin_real : Circle.sin = Real.sin := rfl

instance : CircleLaw ℝ where
  cos_add := Real.cos_add
  sin_add := Real.sin_add
  sin_sq_add_cos_sq := Real.sin_sq_add_cos_sq
  nice_cos x := by
    change niceAt Real.cos (x ())
    exact niceAt_real.mpr (SmoothNear.of_contDiff Real.contDiff_cos)
  nice_sin x := by
    change niceAt Real.sin (x ())
    exact niceAt_real.mpr (SmoothNear.of_contDiff Real.contDiff_sin)
  D_cos x := by
    change dot Real.cos (x ()) = -Real.sin (x ())
    rw [dot_real, Real.deriv_cos]
  D_sin x := by
    change dot Real.sin (x ()) = Real.cos (x ())
    rw [dot_real, Real.deriv_sin]

end Cal

namespace Hyp

open Matrix

class RealAPI : Prop where
  val_unstereo (x : V 4) :
    (ESU.stereo.symm x).2.1 = packQ (spatial x) (Collar.z x)
  frame_unstereo (x : V 4) :
    jac (flat 4) ESU ESU.stereo.symm x * frame x = ESU.frame (ESU.stereo.symm x)
  coframe_unstereo (x : V 4) :
    ESU.coframe (ESU.stereo.symm x) * jac (flat 4) ESU ESU.stereo.symm x = coframe x

  Ederiv_unstereo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ESU → E} {x : V 4} (hf : CmAt ESU 1 f (ESU.stereo.symm x)) (i : Fin 4) :
    Ederiv i f (ESU.stereo.symm x) =
      fderiv ℝ (f ∘ ESU.stereo.symm) x ((frame x).col i)
  D_unstereo {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : ESU → E} {x : V 4} (hf : CmAt ESU 1 f (ESU.stereo.symm x)) (i : Fin 4) :
    Cal.D i (f ∘ ESU.stereo.symm) x =
      ∑ j, coframe x j i • Ederiv j f (ESU.stereo.symm x)

  frame_stereo {p : ESU} (hp : p ∈ ESU.stereo.source) :
    jac ESU (flat 4) ESU.stereo p * ESU.frame p = frame (ESU.stereo p)

  mirror_pt {y : ℝ} (hy : |y| < 2) {w : Collar.V3 ℝ} (hw : w ⬝ᵥ w = 1)
      (t : ℝ) :
    ESU.mirror (ESU.stereo.symm (Collar.pt y t w)) =
      ESU.stereo.symm (Collar.pt (-y) t w)
  mirror_frame {y : ℝ} (hy : |y| < 2) {w : Collar.V3 ℝ} (hw : w ⬝ᵥ w = 1)
      (t : ℝ) :
    coframe (Collar.pt (-y) t w) * Collar.frame (-y) w =
      ESU.mirrorRot (ESU.stereo.symm (Collar.pt y t w)) *
        (coframe (Collar.pt y t w) * Collar.frame y w) *
          diagonal (Collar.put (-1) 1)

  frameRot_inv (x : V 4) : frameRot (-1) x = ESU.mirrorRot (ESU.stereo.symm x)

  unstereo_inversion (x : V 4) :
    ESU.stereo.symm (transform 0 (-1) x) = ESU.inversion (ESU.stereo.symm x)

export RealAPI
  (val_unstereo frame_unstereo coframe_unstereo Ederiv_unstereo D_unstereo frameRot_inv
   unstereo_inversion frame_stereo mirror_pt mirror_frame)

end Hyp

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS

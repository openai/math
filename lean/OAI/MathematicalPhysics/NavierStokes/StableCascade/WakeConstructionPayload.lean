module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.AmbientField.Payload
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.CapsuleExposurePayload
public import OAI.Analysis.Fourier.RectangularTorus.Definition

/-!
# Main chamber: the activation payload

At the interface after writing (Paper IV §GI.a), our *model*
retains from the Main chamber a wake: a spatial field M with
vorticity curl M. We restart the chamber solution from that vorticity.
The writer may discard extremely small errors when handing off M.
Alongside the model, for validation we run a literal solution that
agrees with this broken trajectory up to rapid errors.

We enforce a tight support condition on M. Using this subspace for
the model keeps **all** small perturbations in the support screen;
useful e.g. for regularity of the restarted solution map.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.AsymptoticField.Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace StableCascade.Activation

open Analysis.AsymptoticField RegularStages
open scoped FastVector

class Screens where
  zone : ℕ → Set R3

/-- Number of derivatives in the wake norm. -/
abbrev memoryOrder : ℕ := 800000

variable [Scale] [Params] [Screens]

namespace R

noncomputable def screened (i : ℕ) : Sm.Mask where
  allows f := IsPer (AmbientField.P i) f ∧ ∀ x, x ∉ Screens.zone i → f x = 0 ∧ curl f x = 0
  zero := ⟨.zero, fun _ _ => ⟨rfl, curl_op.const 0 _⟩⟩
  add {f g} df dg hf hg := by
    refine ⟨hf.1.add hg.1, fun x hx => ?_⟩
    obtain ⟨h, h'⟩ := hf.2 x hx
    obtain ⟨k, k'⟩ := hg.2 x hx
    constructor
    · rw [Pi.add_apply, h, k, add_zero]
    · exact (curl_op.add (df x) (dg x)).trans (by rw [h', k', add_zero])
  smul a f hf := by
    refine ⟨(IsPer.const a).smul hf.1, fun x hx => ?_⟩
    obtain ⟨h, h'⟩ := hf.2 x hx
    constructor
    · rw [Pi.smul_apply, h, smul_zero]
    · exact (curl_op.const_smul a f x).trans (by rw [h', smul_zero])

/-- Raw fields for a wake. -/
abbrev Mesh (i : ℕ) := Sm memoryOrder (screened i)

namespace Mesh

variable {i : ℕ} (f : Mesh i) (x : R3)

theorem per : IsPer (AmbientField.P i) f := f.allowed.1

theorem quiet : x ∉ Screens.zone i → f x = 0 ∧ curl f x = 0 := f.allowed.2 x

def mk (f : Sm memoryOrder) (hp : IsPer (AmbientField.P i) f)
    (hq : ∀ x, x ∉ Screens.zone i → f x = 0 ∧ curl f x = 0) : Mesh i :=
  f.mask _ ⟨hp, hq⟩

@[simp] theorem mk_toSm (f hp hq) : (mk f hp hq : Mesh i).toSm = f := rfl
@[simp] theorem coe_mk (f hp hq) : ⇑(mk f hp hq : Mesh i) = f := rfl

end Mesh
end R

/-- Activation payload of the model. -/
abbrev Wake : VS := VS.of (DCol R.Mesh)

/-- Stage restarted at activation. Emits the Main field proxy
for the rest of the slot (zero padding off the interval). -/
class Engine where
  run : Wake ×ₚ AmbientField.WEnv ⇝ CapsuleExposure.Fax

end StableCascade.Activation

/-!
## The writing stage

Paper IV, GM. After the ignition gate in the main chamber we have:

* Scalar signals for the inscription (`wand`) and the throughgoing
  launch record (`z`, a cue).
* The weather: this also determines the profiles at hand-off.

The final gate, the Writer, hands off a proxy field and an
**activation payload** (wake). The inscription programs how
this spatial field should respond to the cue.
-/

namespace StableCascade.WakeConstruction

open Analysis.AsymptoticField RegularStages CapsuleExposure Activation

variable [Scale] [Params] [Width] [Screens]

/-- Launch cue space for writing. Same vector space as `ControllerOperation.Z Width.panel`;
`Cue.X` is also called `Activation.Cue` or `ReturnCalibration.Ignition`. -/
abbrev Cue : VS := VS.of (ColArray (fun i => (Width.panel i).Z) fun _ => ℝ)

class Palette where
  /-- Public inscription. -/
  bits : Data
  /-- Final gate of the writing phase (the Writer). -/
  run : Sky ×ₚ Qty .data ×ₚ Cue ⇝ Fax ×ₚ Wake

end StableCascade.WakeConstruction

end

end OAI.MathematicalPhysics.NavierStokes

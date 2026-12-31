module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Quart.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Control.ControlLoop

/-!
# A fixed family of laser devices for PRS

Cf. [PRS], III.E. We can do the bare design (including choice of profile)
ahead of much of the layout.

Two useful decouplings:

* The device does **not** depend on geometry. Its profile is carried back to the
  actual variables of the equations by the local frame.
* It can be used with different duty times, via a scalar factor on the
  incident profile (a negative quarter power). For instance, two users might
  measure the duty time in different units because one uses zoom coordinates.

`device r` is for gain -1 before strength scaling, with weak error at most `r`.
The angular cap has width `r`. The widths and duty times can even be infinitesimal;
we have tameness in terms of their reciprocal costs.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open EAlg Ultra Stab.Port.Control Stab.Laser
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

abbrev Fiber := Quart.Frame × ℝ × V 3
abbrev Rule := Fiber → Ten ℂ

/-- Contract on a device family, common duty density, incident profiles. -/
structure Sound (D : ℝ → Device) (c : ℝ → ℝ) (W : ℝ → ℝ → Rule) : Prop where
  duty_ok : Device.Duty c
  nice {r : ℝ} : 0 < r → r ≤ 1 → Device.Nice (D r) r
  test {r : ℝ} : 0 < r → r ≤ 1 → Device.Test (D r) (-1) c r
  tame {β : Budget} {r : Hy ℝ} (hr : Ev (0 < r ∧ r ≤ 1)) (hr' : r⁻¹ ≲[β] 1)
      {y : Hy (Desk → ℝ)} :
    Tame β y → Tame β (D r y)
  links {r δ : ℝ} : 0 < r → r ≤ 1 → 0 < δ →
    ∀ (f : Quart.Frame), Quart.Valid f → ∀ t,
      Quart.Links (D r) δ (t / δ) f (fun d => W r δ (f, t, d))
  support {r δ : ℝ} : 0 < r → r ≤ 1 → 0 < δ →
    ∀ (f : Quart.Frame), Quart.Valid f → ∀ t d, rad d = 1 → W r δ (f, t, d) ≠ 0 →
      (t, skyDrop d) ∈ Stab.Port.Control.duty δ r
  jets {β : Budget} {r δ : Hy ℝ} (hr : Ev (0 < r ∧ r ≤ 1)) (hp : Ev (0 < δ))
      (cr : r⁻¹ ≲[β] 1) (cδ : δ⁻¹ ≲[β] 1)
      (x : Hy Fiber) (x₀ : Fiber) (hx : Near (𝓝 x₀) x) (hf : Quart.Valid x₀.1) :
    SmoothJetAt β 1 (W r δ) x

/-- Fix a choice in advance. -/
def selection : (ℝ → Device) × (ℝ → ℝ) × (ℝ → ℝ → Rule) :=
  Classical.epsilon (fun p => Sound p.1 p.2.1 p.2.2)

def device : ℝ → Device := selection.1
def duty : ℝ → ℝ := selection.2.1

/-- First harmonic of incident profile, before strength scaling;
arguments frame, proper time, sky direction. -/
def work : ℝ → ℝ → Rule := selection.2.2

class API : Prop where
  sound : Sound device duty work

theorem API.mk_of_sound {D c W} (h : Sound D c W) : API :=
  ⟨Classical.epsilon_spec (p := fun p => Sound p.1 p.2.1 p.2.2) ⟨(D, c, W), h⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Flint

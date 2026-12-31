module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.FourierAPI

/-!
# Angular summation, interface for flat waves

Free Fourier superpositions of plane waves (with positive temporal frequency),
and estimates on the resulting pulses. As in Mk2.1, we use angular stationary
phase near the critical direction and ordinary nonstationary phase outside.
The full argument also works with perturbed phases, used for the curved
construction. Here we specialize to flat phases.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

set_option autoImplicit false

@[expose] public section
noncomputable section

open Topology Set MeasureTheory Ultra Zoom
open scoped ContDiff FastInstances FastInstances.Normed

local notation "X" => V 4
local notation "Y" => V 3

namespace Free

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def wave [NormedSpace ℂ E] (r : ℝ) (f : Y → X → E) (z : X) : E :=
  ∫ ξ, Complex.exp (Complex.I * (((Profile.freq ξ ⬝ᵥ z) / r : ℝ) : ℂ)) • f ξ z

abbrev test (b : Budget) (r A : Hy ℝ) (f : Hy (Y → X → E)) (z : Hy X) (ξ : Hy Y) :=
  AllJetAt b A (fun p : Y × X => f p.1 (z + R r z • p.2)) (ξ,0)

/-- Amplitude hypothesis at a single target. The amplitude may depend also
on the target variable; jets tested on unit frequency scale and full R-scale
in the target. Spectral support in an annulus. -/
structure Symbol (b : Budget) (r A : Hy ℝ) (f : Hy (Y → X → E)) (z : Hy X) : Prop where
  band : ∃ L : Hy ℝ, L ≐[b] 1 ∧ Ev (0 < L ∧ ∀ᶠ y in 𝓝 z, ∀ ξ, f ξ y ≠ 0 → rad ξ ∈ Icc L⁻¹ L)
  jet (ξ : Hy Y) : test b r A f z ξ

/-- Vanishing to all standard jet orders in direction w. -/
def Quiet (b : Budget) (r : Hy ℝ) (f : Hy (Y → X → E)) (z : Hy X) (w : Hy Y) : Prop :=
  ∀ ξ : Hy Y, rad ξ ≐[b] 1 → rad (dir ξ - w) ≺[b] 1 → test b r 0 f z ξ

structure Estimates [NormedSpace ℂ E]
    (b : Budget) (r A : Hy ℝ) (f : Hy (Y → X → E)) (z : Hy X) : Prop where
  thin (m : ℕ) : Thin b r (A * (r / R r z) * (r / d r z)^m) (wave r f) z
  quiet {h : Hy Half} (hz : Ev (OnCone h r z)) (hf : Quiet b r f z (bearing h z)) (m : ℕ) :
    Reg b r (A * (r / R r z)^m) (wave r f) z

end Free

class AngularTheory : Prop where
  free {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    {b : Budget} {r A : Hy ℝ} {f : Hy (Y → X → E)} {z : Hy X}
    (hr : Ev (0 < r)) (hf : Free.Symbol b r A f z) :
    Free.Estimates b r A f z
  wave [Zoom] [Early] {p : Hy Profile} (hp : Band p) (z : Hy (V 4)) (j : ℕ) :
    Thin (flat z) 1 (1 / (R 1 z * d 1 z ^ j)) (Profile.wave p) z
  wave_quiet [Zoom] [Early] {p : Hy Profile} (hp : Band p)
    {S : Hy (Set (V 3))} (hs : Ev (Profile.Support p S))
    {h : Hy Half} {z : Hy (V 4)} (hz : Ev (OnCone h 1 z))
    (hc : Clear S (bearing h z)) (j : ℕ) :
    Reg (flat z) 1 (1 / (R 1 z ^ j)) (Profile.wave p) z

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse

module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsCapSysDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsGalaxyYears

/-!
# Spatial commutator gain for the quantized phase

In propagating the front through focal returns (ADS Y early window),
we commute the phase with observables transported on the rays. The gain
here applies directly to observables at annular scale with a Lipschitz
principal profile. As for the other gains for the potential, it reflects
the separation between the smallest patch size and the relevant
wavelengths.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Ultra RM Years Micro

variable [Request] [Design] [Scene] [Press]

/-- Contract. The observable's Lipschitz rate may be the inverse
patch size; just its symbol should preserve sign. -/
class PressSpaceComm : Prop where
  comm {v : Hy PartVeil} (hv : PartVeil.Basic v) (t : Hy ℝ)
    {A : Hy ℝ} (hA : Ev (0 ≤ A))
    {X : Hy (SOp WaveIx WaveIx)} {a : Hy (Page.space.Sym WaveIx WaveIx)}
    (hX : Snap .space faint A v.p v.R⁻¹ 256 1 X a)
    (hs : Ev (∀ x ξ j i, a x ξ j i ≠ 0 → j.1 = i.1)) :
    OMB faint 1 1 (v.space t ⊚ X - X ⊚ v.space t)
      (A / v.R * (N ^ (0.05 : ℝ) / (v.p * v.R)))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front

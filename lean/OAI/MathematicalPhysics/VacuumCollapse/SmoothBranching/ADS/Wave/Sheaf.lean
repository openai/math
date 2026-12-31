module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Loom
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackRad

/-!
Families of packets on the station lattice in the reflecting problem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc

variable [Request] [Design] [Block] [Loom]

/-- Radiation packets at one site, indexed by Fourier label. -/
abbrev Sheaf := Word → Rad

/-- Radiation packets at all sites. -/
abbrev Bank := Site → Sheaf

/-- Jointly liftable family. No condition off integer labels. -/
abbrev Sheaf.Joint {X R : Type} [Reps X R] (x : X → Sheaf) (U : Set X) : Prop :=
  LiftsOn (fun p : X × Word × Pack.Sp => x p.1 p.2.1 p.2.2)
    {p | p.1 ∈ U ∧ IntWord p.2.1}

/-- Jointly liftable family. No condition off integer labels. -/
abbrev Bank.Joint {X R : Type} [Reps X R] (x : X → Bank) (U : Set X) : Prop :=
  LiftsOn (fun p : X × Site × Word × Pack.Sp => x p.1 p.2.1 p.2.2.1 p.2.2.2)
    {p | p.1 ∈ U ∧ IntWord p.2.2.1}

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

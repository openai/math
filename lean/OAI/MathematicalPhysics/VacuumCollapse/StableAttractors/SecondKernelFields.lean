module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelTrace
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Events

/-!
# Forward and adjoint fields for beat rigidity

[V] I1.1, I1.5 and J1.3. Here `Beat.Z` uses a raw future momentum;
`Kernel.Port` uses a sky direction (past phase, normalized). These
abbreviations have the same underlying type; do not confuse them.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Beat ER Kernel Veil Weak MeasureTheory
open Source (Config)

namespace Beat.Z

/-- Raw momenta to unnormalized sky parameters. -/
def sky (z : Beat.Z) (G : Pt → Mat 4) : Port :=
  (z.1, (G z.1).skyFrame.slice.tp.mv z.2)

end Beat.Z

namespace Station

variable {c : Config} (s : Station c)

/-- Past transform (future momentum sign). -/
def incoming (w : TenF) (z : Z) : ℝ :=
  ∫ t in Set.Iic z.time,
    -Beat.varH s.orbit.pull w (z.atTime s.glass t)

/-- Future-transform integral (future momentum sign). -/
def outgoing (w : TenF) (z : Z) : ℝ :=
  ∫ t in Set.Icc z.time (s.finish (z.sky s.glass)),
    Beat.varH s.orbit.pull w (z.atTime s.glass t)

/-- Forward dark data. -/
def forward (b : s.U) : Beat.Dark :=
  ⟨s.orbit.pull, s.unstableField b, s.incoming (s.unstableField b)⟩

/-- Adjoint dark data. -/
def backward (v : s.U →L[ℝ] ℝ) : Beat.Dark :=
  ⟨s.orbit.pull, s.adjointField v, s.outgoing (s.adjointField v)⟩

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

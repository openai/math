module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kernel.Port
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Play.SecondKernelUnstable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondFocusJob
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondStationOrbit

/-!
# Retarded and unstable readings

[V] I1. All readings are in aligned coordinates, using variation of
the whole aligned metric (including chart motion); this matters when
integrating from the past end. The definition is identical for unstable
and retarded evolutions. At a port away from the chart motion this gives
the expected retarded, fixed-chart reading (`Aerial`). We again use total
definitions; the readings are intended at eligible inbound ports. See
`Speaker` (e.g. for convergence).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Aug ER Kernel Veil
open Source (Config)

variable {c : Config}

namespace Aug.Play

variable (p : Play c)

/-- Variation in aligned coordinates (no profile/speed variation). -/
def linPull (x : Run c ℝ) : TenF :=
  fun y => p.lin (fun r => r.pull y) 0 x

def reading (x : Run c ℝ) (q : Port) : ℝ :=
  Kernel.reading (ER.tensor p.pull) (p.linPull x) q

def retReading (f : Tensor ℝ) (q : Port) : ℝ := p.reading (p.ret f) q

end Aug.Play

namespace Station

variable (s : Station c)

/-- Real unstable space of the interior problem. -/
abbrev U := ↥s.orbit.Unstable

/-- Rescaled metric in aligned coordinates for station kernel analysis.
Definitionally the same field as `Focus.Job.G` at the job's root. -/
abbrev glass : Pt → Mat 4 := tensor s.orbit.pull

/-- Metric field for an unstable vector. -/
def unstableField (b : s.U) : TenF := s.orbit.linPull (s.orbit.continued b)

/-- Reading on the unstable space, characterized at eligible ports. -/
def C (p : Port) : s.U →L[ℝ] ℝ :=
  Classical.epsilon fun T => ∀ b, T b = reading s.glass (s.unstableField b) p

/-- Punctured open smooth domain for all kernels and adjoint fields. -/
def clear : Set Pt :=
  interior {x | x ∈ s.orbit.D ∧ X.tail x ≠ Cyl.focus ∧ TemporalAt ⊤ s.glass x}

end Station

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphere
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic

/-!
# Angular detector tests

For the trace-free Hessian tests of [V] §I, we use the mixed second
derivative in a pair of orthonormal tangent directions. We use ambient
extensions throughout. Indeed this test kills affine functions and
is independent of smooth extension: if the difference vanishes on
the unit sphere, its tangential Hessian block is proportional to the
tangent metric; the mixed entry thus vanishes for orthogonal directions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false
@[expose] public section
noncomputable section

/-- Data for an angular second-derivative test. -/
abbrev Detector := X 3 × X 3 × X 3

namespace Detector

variable (s : Detector)

abbrev d : X 3 := s.1
abbrev b : X 3 := s.2.1
abbrev c : X 3 := s.2.2

/-- Unit observation direction `d`, with orthonormal tangent basis `b`, `c`. -/
structure Good : Prop where
  d : s.d ∈ shell 3
  b : s.b ∈ shell 3
  c : s.c ∈ shell 3
  db : s.d ⬝ᵥ s.b = 0
  dc : s.d ⬝ᵥ s.c = 0
  bc : s.b ⬝ᵥ s.c = 0

/-- Ambient second derivative at `d` in directions `b`, `c`. -/
def test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X 3 → E) : E :=
  iteratedFDeriv ℝ 2 f s.d ![s.b, s.c]

end Detector

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

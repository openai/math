module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.SecondKernelConcert
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelBack -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.KCube.SecondKernelCoda

-- internal

/-!
# Beat cube continuation (V J1)

Forward continuation: `Coda`.
Adjoint continuation: `Back`. Interface: `Concert`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Concert

set_option autoImplicit false

open Beat Wedge

variable {c : Source.Config} {s : Station c} {D : Drum} {R : ℝ} {K : Scale}
  {δ : ℋ ℝ} {q : ℋ (Cube (Station c))}

/-- Given a beat cube of stations with persistence of the geometry and of
a lower bound on unstable rank, and with polynomial difference estimates
for metric, chart and branch parameters: unstable rank is preserved, and
we have continuation estimates for forward and adjoint dark spaces. -/
public theorem music [c.Ready] (h : Concert s D R K δ q)
    (hr : Ev (∀ i j, Module.finrank ℝ s.U ≤ Module.finrank ℝ (q i j).U)) :
    Music s D R K δ q := /-impl-/ by
  obtain ⟨C⟩ := KCube.Circuit.make h hr
  exact ⟨KCube.cubeAll (fun i j => (C.joined i j).mono fun h =>
    h.equiv.symm.toLinearEquiv.finrank_eq),
    C.front_music, C.back_music⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station.Concert

module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondKernelReading

/-!
# Accessors for the open smooth region

See AirAPI for `Good.mem_clear` to gain membership,
`Good.clear_airGap`, `Good.clear_inside` for the horizon side.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

set_option autoImplicit false
public section

open Set Filter Topology Cyl
variable {c : Source.Config} {s : Station c} {x : X 4}

lemma isOpen_clear : IsOpen s.clear := /-impl-/ isOpen_interior

lemma temporal_clear (hx : x ∈ s.clear) : TemporalAt ⊤ s.glass x := /-impl-/
  (interior_subset hx).2.2

lemma eventually_temporal_clear (hx : x ∈ s.clear) :
    ∀ᶠ y in 𝓝 x, TemporalAt ⊤ s.glass y := /-impl-/
  (isOpen_clear.eventually_mem hx).mono fun _ => temporal_clear

lemma clear_nonfocus (hx : x ∈ s.clear) : X.tail x ≠ focus := /-impl-/
  (interior_subset hx).2.1

lemma clear_subset_interior_tube : s.clear ⊆ interior (tube 1) := /-impl-/
  interior_mono fun _ hx => hx.1

lemma clear_subset_tube : s.clear ⊆ tube 1 := /-impl-/
  clear_subset_interior_tube.trans interior_subset

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Station

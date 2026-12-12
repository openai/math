module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Root
public import OAI.AlgebraicGeometry.ZilberPink.Period.System

/-!
# A connected area of a root chart in a sector
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Period _root_.Topology Set OAI.NumberTheory.Transcendence.Groups

variable {ι : Type} [Fintype ι] {i : FI}
variable (X : AffineSystem i) (π : i → ι) (j : X.patch) (r : Root ι) (x : ι → ℂ)

/-- The connected component at x within the sector. -/
def area : Set (ι → ℂ) :=
  connectedComponentIn (r.base ∩ {y | y ∘ π ∈ X.U j}) x

/-- Our setup about x: root chart point projecting into the sector,
with whole hull projecting into instrument base. -/
structure InArea : Prop where
  inj : Function.Injective π
  mem : x ∈ r.base
  sector : x ∘ π ∈ X.U j
  projects : MapsTo (fun y => y ∘ π) (r.hull x) X.base

variable {X π j r x} {y : ι → ℂ}

theorem area_mem (hy : y ∈ area X π j r x) : y ∈ r.base :=
  (connectedComponentIn_subset _ _ hy).1

theorem area_sector (hy : y ∈ area X π j r x) : y ∘ π ∈ X.U j :=
  (connectedComponentIn_subset _ _ hy).2

theorem area_component : area X π j r x ⊆ connectedComponentIn r.base x :=
  connectedComponentIn_mono _ inter_subset_left

theorem area_hull : area X π j r x ⊆ r.hull x :=
  area_component.trans subset_closure

theorem area_eq (hy : y ∈ area X π j r x) :
    area X π j r y = area X π j r x :=
  (connectedComponentIn_eq hy).symm

theorem area_hull_eq (hy : y ∈ area X π j r x) :
    r.hull y = r.hull x :=
  congrArg closure (connectedComponentIn_eq (area_component hy)).symm

namespace InArea
variable (h : InArea X π j r x)
include h

theorem self : x ∈ area X π j r x :=
  mem_connectedComponentIn ⟨h.mem, h.sector⟩

theorem repoint (hy : y ∈ area X π j r x) : InArea X π j r y :=
  ⟨h.inj, area_mem hy, area_sector hy, area_hull_eq hy ▸ h.projects⟩

theorem connected : IsConnected (area X π j r x) :=
  ⟨⟨_, h.self⟩, isPreconnected_connectedComponentIn⟩

end InArea

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

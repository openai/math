module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasBasic

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

set_option autoImplicit false

variable {d : ℕ}

/-- A closed smooth manifold, presented as an atlas on the whole point space. -/
structure Closed (M : Atlas d) : Prop where
  good : M.Good ⊤
  isOpen : M.Open
  pts : M.pts = Set.univ
  compact : IsCompact M.pts

/-- Closed, connected smooth manifold. We take the full smooth atlas. -/
structure ClosedConn (M : Atlas d) : Prop extends M.Closed where
  connected : IsConnected M.pts
  secondCountable : SecondCountableTopology M
  full : ∀ c : Chart d M, M.IsChart ⊤ c → IsOpen c.box → c ∈ M.charts

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Atlas

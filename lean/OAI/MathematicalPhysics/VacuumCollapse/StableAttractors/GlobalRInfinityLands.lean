module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRBridge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoLocalLevel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GlobalRLaunch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoGeodesicDef

/-!
# Landing on the horizon

We call the bridge's entry and exit surfaces respectively its "foot" (spacelike)
and "edge" (physical horizon). The condition `Lands` says an observer reaches
the edge, possibly at a specified subset; `landings` are these observers.

Importantly, this makes sense with just the bridge interface. It can be used
both as an output of the causal classification, and as a hypothesis to
prove passage for given observers in whole families of extensions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set

/-- Ambient development assumptions used in horizon arguments. -/
structure ST.Stage (S : ST) (base : Set S) (Λ : ℝ) (J : ℕ) : Prop where
  regular : S.Regular 40
  open_ : S.Open
  sc : SecondCountableTopology S.pts
  connected : IsConnected S.pts
  level : S.Level J
  vac : S.Vacuum Λ
  cauchy : S.Cauchy base
  slice : S.Slice base

namespace Global.Bridge

variable {S : ST} (B : Bridge S)

/-- A fall from the foot reaching the edge. -/
structure Flight (u : S.TanPt) (t : ℝ) (x : ℝ → B.world) (v : ℝ → X 4) : Prop where
  pos : 0 < t
  geo : B.world.Geodesic x v (Icc 0 t)
  foot : x 0 ∈ B.foot
  base : B.into (x 0) = u.base
  vel : (B.pre.diff S.toAtlas B.into (x 0)).mv (v 0) = u.vec
  inside : MapsTo x (Ico 0 t) B.inside
  edge : x t ∈ B.edge

def Lands (u : S.TanPt) (D : Set B.world) : Prop :=
  ∃ t x v, B.Flight u t x v ∧ x t ∈ D

def landings (base : Set S) (D : Set B.world) : Set S.TanPt :=
  {u ∈ S.launch base | B.Lands u D}

end Global.Bridge

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

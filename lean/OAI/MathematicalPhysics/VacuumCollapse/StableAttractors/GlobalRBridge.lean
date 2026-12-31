module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CollapsePatch
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece

/-!
# Bridge to the horizon

The shared interface for treating a Cauchy horizon (or an open piece of
one) of a collapse. Physical spacetime only. To be used for visibility
and extensions; provided both for an AF and a closed collapse.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Filter Topology

namespace ST

variable (S : ST)

/-- Outflowing null boundary. -/
def EdgeAt (edge : Set S) (p : S) : Prop :=
  ∃ f, S.InFace edge f p ∧ S.FuncAt 41 f p ∧
    ∀ᶠ q in 𝓝[S.pts] p, q ∈ edge →
      S.Lightlike q ((S.g q).inv.mv (S.grad f q))

/-- Boundary consists of two separated faces: a spacelike initial surface
and a null edge disjoint from it. -/
structure Panel (foot edge : Set S) : Prop where
  foot_sub : foot ⊆ S.pts
  edge_sub : edge ⊆ S.pts
  disjoint : Disjoint foot edge
  offFoot : RelOpen S.pts (S.pts \ foot)
  offEdge : RelOpen S.pts (S.pts \ edge)
  baseAt : ∀ p ∈ foot, S.BaseAt foot p
  edgeAt : ∀ p ∈ edge, S.EdgeAt edge p
  interior : ∀ p ∈ S.pts, p ∉ foot → p ∉ edge → S.Interior p

/-- A temporal level-J chart through an edge patch (the metric
continuation past the edge need not satisfy Einstein's equation). -/
structure EdgeChart (foot edge : Set S) (Λ : ℝ) (J : ℕ)
    (U : Set (X 4)) (G : X 4 → Mat 4) (d : X 4 → ℝ) (f : X 4 → S) : Prop where
  isOpen : IsOpen U
  regular : ∀ x ∈ U, MetricAt 40 G x
  temporal : ∀ x ∈ U, Temporal (G x)
  level : ∀ x ∈ U, HAt J G x
  vac : ∀ x ∈ U, d x ≤ 0 → StableAttractors.ric G x = Λ • G x
  reg : COn 41 d U
  null : ∀ x ∈ U, d x = 0 →
    StableAttractors.Lightlike (G x) dtCov (-(G x).inv.mv (fun i => pd i d x))
  piece : (coord {x ∈ U | d x ≤ 0} G).OpenPiece S 40 f
  thick : Thick {x ∈ U | d x ≤ 0}
  offFoot : ∀ x ∈ U, d x ≤ 0 → f x ∉ foot
  edge_at : ∀ x ∈ U, d x ≤ 0 → (f x ∈ edge ↔ d x = 0)

end ST

namespace Global

/-- Spacetime (`world`) reaching to the horizon (`edge`), with placement
(`into`) of the pre part. -/
structure Bridge (S : ST) where
  world : ST
  foot : Set world
  edge : Set world
  into : world → S

namespace Bridge

variable {S : ST} (B : Bridge S)

def inside : Set B.world := B.world.pts \ B.edge

abbrev pre : ST := B.world.sub B.edgeᶜ

def region : Set S := B.into '' B.inside

/-- Geometry through the horizon; the pre part placed as a relatively
open, past-closed prefix in the future of the base. Doesn't yet use
curvature blow-up. -/
structure Window (base : Set S) (Λ : ℝ) (J : ℕ) : Prop where
  reg : B.world.Regular 40
  sc : SecondCountableTopology B.world.pts
  vac : B.world.Vacuum Λ
  panel : B.world.Panel B.foot B.edge
  nonempty : B.edge.Nonempty
  level : ∀ p ∈ B.edge,
    ∃ U G d f, B.world.EdgeChart B.foot B.edge Λ J U G d f ∧ p ∈ f '' {x ∈ U | d x ≤ 0}
  strong : B.world.Strong
  based : B.pre.Based
  isoEmb : B.pre.IsoEmb S B.into
  map : B.pre.Map S.toAtlas 41 B.into
  relOpen : RelOpen (S.J base) B.region
  initial : ∀ p ∈ B.inside, B.into p ∈ base ↔ p ∈ B.foot
  above : B.region ⊆ S.J base
  down : ∀ ⦃p q⦄, p ∈ S.J base → S.Le p q → q ∈ B.region → p ∈ B.region

/-- Geometry, including the non-accumulation needed for attaching extensions. -/
structure Portal (base : Set S) (Λ : ℝ) (J : ℕ) : Prop extends B.Window base Λ J where
  away : ∀ p ∈ B.edge, ∀ q ∈ S.pts, ∃ U ∈ 𝓝 q,
    ∀ᶠ x in 𝓝[B.inside] p, B.into x ∉ U

/-- Reachability: the emission events send to every edge point;
they eventually escape every compact set in the bridge itself. -/
structure Reaches (ev : S → ℝ → Prop) : Prop where
  send : ∀ q τ, ev q τ → ∃ p ∈ B.inside, B.into p = q ∧ ∀ r ∈ B.edge, B.world.Lt p r
  escapes : ∀ K ⊆ B.world.pts, IsCompact K →
    ∀ᶠ τ in atTop, ∀ p ∈ B.inside, ev (B.into p) τ → p ∉ K

end Bridge
end Global

namespace CollapsePatch

/-- Bridge in a closed collapse: the early strip through its horizon. -/
abbrev bridge {S : ST} (P : CollapsePatch S) : Global.Bridge S :=
  ⟨P.early.strip, X.cons 0 '' EarlySlab.disc, P.early.edge, P.place⟩

end CollapsePatch

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoMGDev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBoundary
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGluePiece
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoLocalLevel

/-!
# The maximal globally hyperbolic development

We use the classical category of [V] A6.3. `MG` means a development
universal **in this category** (arrows as in `Geo.MG.Dev`).
Higher regularity is an additional property (`AtLevel`).

Intended with a nonempty smooth initial three-manifold (no boundary).
As elsewhere, point types are in `Type`; unused points allowed (thus
maps are total but arbitrary off the actual points). Nonemptiness
ensures we can always extend maps in this way.

See `Geo.MG.API` for existence, uniqueness, regularity and restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open Set Filter
open scoped Topology

set_option autoImplicit false

namespace Dev

variable {M : Atlas 3}

/-- Classical development: a Hausdorff second countable vacuum spacetime (no boundary),
with a `C^41` atlas, `C^40` metric and `C^40` marking of the initial surface inducing the
given data. This spacelike hypersurface must be Cauchy. -/
structure Develops (D : Dev M) (Λ : ℝ) (d : CData M) : Prop extends D.Realizes d where
  reg : D.Regular 40
  open_manifold : D.Open
  sc : SecondCountableTopology D.pts
  vac : D.Vacuum Λ
  cauchy : D.Cauchy D.base

/-- Maximal globally hyperbolic development. -/
structure MG (D : Dev M) (Λ : ℝ) (d : CData M) : Prop extends D.Develops Λ d where
  universal : ∀ E : Dev M, E.Develops Λ d → ∃ f, E.Arrow D f

/-- Regularity at level `J`, using compatible charts with metric locally
in `H^J` (smooth for `J = ⊤`); transitions one order higher.
We also require charts of this kind flattening the marking to the standard
inclusion in any given initial-atlas coordinates. -/
structure AtLevel (D : Dev M) (J : ℕ∞) : Prop extends D.Level J where
  adapted : ∀ c ∈ M.charts, ∀ p ∈ c.dom, ∃ b : Chart 4 D,
    D.LevelChart J b ∧ D.mark p ∈ b.dom ∧
    b.coord ∘ D.mark =ᶠ[𝓝[M.pts] p] X.cons 0 ∘ c.coord

/-- Forward development. One-sided: the initial surface is the past
spacelike boundary, and every causal curve has a past limit. -/
structure Forward (D : Dev M) (Λ : ℝ) (d : CData M) : Prop extends D.Realizes d where
  reg : D.Regular 40
  sc : SecondCountableTopology D.pts
  vac : D.Vacuum Λ
  base : D.Base D.base
  based : D.Based

/-- Restriction to causal future of initial surface. -/
abbrev cut (D : Dev M) : Dev M :=
  ⟨D.sub (D.J D.base), D.mark⟩

/-- Reverse the time orientation. -/
abbrev reverse (D : Dev M) : Dev M :=
  ⟨D.rev, D.mark⟩

end Dev

namespace ST

/-- A one-sided spacetime occurs as a prefix of another one, relative
to specified bases. The image is open within the causal future of
the target base and is downward closed there. -/
structure PrefixOf (S T : ST) (s : Set S) (t : Set T) (f : S → T) : Prop
    extends S.Piece T 40 f where
  base : ∀ p ∈ S.pts, f p ∈ t ↔ p ∈ s
  relOpen : RelOpen (T.J t) (f '' S.pts)
  past : ∀ ⦃p q⦄, T.Le p q → q ∈ f '' S.pts → p ∈ T.J t → p ∈ f '' S.pts

end ST

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

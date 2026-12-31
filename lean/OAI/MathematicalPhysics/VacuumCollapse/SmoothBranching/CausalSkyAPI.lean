module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Sky.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorGeoDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorVacuum

/-!
# The last cut, visibility and arrival times

Headline predicates for the conclusions involving visibility from future null infinity.
See the manuscript (Theorems A and C; Parts 2/3 of the causal reduction; Ii2, Ij1, An1).

Typical variables:
* `g` physical metric, on the extension `P` of the predictable region `M`.
* `h` conformal metric, on the completion `D` of `P` (physical interior).
* `F` sky data for that conformal completion (see `Sky.Frame`). We use both an auxiliary
  optical label `u`, conveniently cutting off at zero in Theorem A, and the Bondi time
  `F.bondi (u,θ)`.
* `B` the completed predictable region: `M` together with the ordinary portion of Scri,
  **not** including the last cut.

All these regions are subsets of a single ambient manifold.
No claim of canonicity across different choices of completion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section

section

open Filter Set
open scoped Topology

variable {N : Mfd 4}

/-- `x` can signal timelike to ordinary Scri (in the completion `B`). -/
def Lor.Visible (h : Lor N) (M B : Set N) (x : N) : Prop :=
  ∃ q ∈ B \ M, h.Chron B x q

namespace Sky

variable (F : Sky N)

/-- Last cut (optical label): supremum of ordinary Scri on this generator. -/
def cut (B : Set N) (θ : sph 2) : ℝ :=
  sSup {u | u < F.top ∧ F.e (u, θ) ∈ B}

/-- Last cut in Bondi time. -/
def last (B : Set N) (θ : sph 2) : ℝ :=
  F.bondi (F.cut B θ, θ)

/-- Our ordinary null infinity, giving in particular `-∞ < u_B < last B θ` by
`Frame.bondi_Iio`. Exactly the part that attaches regularly in this completion:
within `D`, `B` amounts to all nearby physical points belonging to `M`.
In conjunction with `Lor.Exhausts`, every future-complete null ray arrives
either at ordinary infinity or the cut itself. -/
structure End (g h : Lor N) (M B P D : Set N) : Prop where
  frame : F.Frame g h P D
  sub : B ⊆ D
  eq : M = B ∩ P
  attaches : ∀ x ∈ D, x ∈ B ↔ ∀ᶠ y in 𝓝 x, y ∈ P → y ∈ M
  cut_lt : ∀ θ, F.cut B θ < F.top
  continuous_cut : Continuous (F.cut B)
  continuous_last : Continuous (F.last B)
  face : ∀ u, u < F.top → ∀ θ, F.e (u, θ) ∈ B ↔ u < F.cut B θ
  corner : ∀ u, u < F.top → ∀ θ, F.e (u, θ) ∈ closure M ↔ u ≤ F.cut B θ
  gh : h.GH B
  /-- Thus a timelike signal in B (`Visible`) is in M until the very end. -/
  phys : ∀ ⦃x y⦄, h.Chron B x y → x ∈ M

/-- Ordinary-Scri arrival labels (causal endpoints; paths along boundary allowed). -/
def receptions (h : Lor N) (B : Set N) (x : N) (θ : sph 2) : Set ℝ :=
  {u | u < F.cut B θ ∧ h.Causal B x (F.e (u, θ))}

/-- First-arrival label (in the situations proved in `Arrivals`). -/
def first (h : Lor N) (B : Set N) (x : N) (θ : sph 2) : ℝ :=
  sInf (F.receptions h B x θ)

/-- Bondi gap between the cut and first arrival. -/
def gap (h : Lor N) (B : Set N) (x : N) (θ : sph 2) : ℝ :=
  F.last B θ - F.bondi (F.first h B x θ, θ)

/-- A first arrival on this generator, realized by light.
Here arrival means simply having the specified endpoint (limit).
`least` uses *all* causal receptions, so in particular excludes any
earlier light arrival in the ordinary part: the causal relation in B
is closed relative to B by `End.gh`. -/
structure FirstLight (g h : Lor N) (M B : Set N) (x : N) (θ : sph 2) : Prop where
  least : IsLeast (F.receptions h B x θ) (F.first h B x θ)
  light : ∃ p : Tangent N, p.base = x ∧ p.vec ≠ 0 ∧ g.IsCausal p ∧ g.normSq p = 0 ∧
    Ici 0 ⊆ g.life M p ∧ Tendsto (g.pos M p) atTop (𝓝 (F.e (F.first h B x θ, θ)))

/-- Every emission reaches every generator first by light, and first arrivals
increase to the excluded cut uniformly. First arrivals are taken in optical labels,
hence also first in Bondi time by the frame monotonicity. -/
structure Arrivals (g h : Lor N) (M B : Set N) (a : ℝ) (γ : ℝ → Tangent N) : Prop where
  mem : ∀ t ∈ Ioo a 0, (γ t).base ∈ M
  earlier : ∀ t ∈ Ioo a 0, ∀ x, g.Causal M x (γ t).base → ∀ θ, F.FirstLight g h M B x θ
  cont : ContinuousOn (fun p : ℝ × sph 2 => F.first h B (γ p.1).base p.2)
    (Ioo a 0 ×ˢ univ)
  strictMono : ∀ θ, StrictMonoOn (fun t => F.first h B (γ t).base θ) (Ioo a 0)
  uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (0 : ℝ),
    ∀ θ, F.cut B θ - F.first h B (γ t).base θ < ε
  gap_pos : ∀ t ∈ Ioo a 0, ∀ θ, 0 < F.gap h B (γ t).base θ
  gap_cont : ∀ t ∈ Ioo a 0, Continuous (F.gap h B (γ t).base)
  gap_uniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] (0 : ℝ),
    ∀ θ, F.gap h B (γ t).base θ < ε

theorem Arrivals.at_emit {F : Sky N} {g h : Lor N} {M B : Set N} {a : ℝ}
    {γ : ℝ → Tangent N} (ha : F.Arrivals g h M B a γ)
    (t : ℝ) (ht : t ∈ Ioo a 0) (θ : sph 2) :
    F.FirstLight g h M B (γ t).base θ :=
  ha.earlier t ht _ (.refl (ha.mem t ht)) θ

end Sky
end

/-!
## Sky reduction: interface

The common pre-plus-scri setup is `Pre`, with reachability hypotheses
`Paint` (both theorems) and `Closed` (stronger, closed example).
The output is the last cut, the visibility criteria, sky receptions, and
the application of the trapped-surface argument.

In particular, in `Closed` we use optical cylinders:
* each corner (label zero) is reachable from some nonpre physical event, and
* each horizon point reaches some corner.

Thus to see all angles it suffices to signal timelike to all horizon points;
to be visible it suffices to signal to any.
In the creased case `Paint`, we do *not* assume a cylinder or an
a priori cutoff label function. See Ii and An1 (in particular
An1.2; the closed optical cutoff is at label -1 in Am, shifted here).

See `Sky.Build` for the last-cut and visibility proofs, first arrivals
(compactness, null connections), and the singular-emitter and
trapped-surface arguments. The latter uses
the variation and Edge results with cuts given directly by the optical
coordinate (see the constant cutoff above). `Sky.Build` assembles
`API`. No external assumptions specific to this API.
-/

namespace Sky

open Filter Set
open scoped Topology

section
variable {N : Mfd 4} (F : Sky N)

/-- Pre is open and a past set, relatively to the physical-plus-boundary region `D`. -/
structure Pre (g h : Lor N) (M B P D : Set N) : Prop where
  ok : F.Ok g h P D
  reg : g.Regular 2 P
  eq : M = B ∩ P
  sub : B ⊆ D
  nhds : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ B
  past : h.PastSet D B

/-- Painted points (nonpre) on the boundary are reachable from physical paint;
each generator has both painted and unpainted points. -/
structure Paint (g h : Lor N) (M B P D : Set N) : Prop extends F.Pre g h M B P D where
  bracket : ∀ θ, (∃ u, u < F.top ∧ F.e (u, θ) ∈ B) ∧ (∃ u, u < F.top ∧ F.e (u, θ) ∉ B)
  reaches : ∀ x ∈ D \ P, x ∉ B → ∃ y ∈ P \ M, h.Causal D y x

/-- The optical corner at label zero. -/
structure Closed (g h : Lor N) (M B P D : Set N) : Prop extends F.Pre g h M B P D where
  pos : 0 < F.top
  face : ∀ u, u < F.top → ∀ θ, F.e (u, θ) ∈ B ↔ u < 0
  reach : ∀ θ, ∃ y ∈ P \ M, h.Causal D y (F.e (0, θ))
  escape : ∀ x ∈ P ∩ frontier M, ∃ θ, h.Causal D x (F.e (0, θ))

end

open scoped ContDiff

class API : Prop where
  paint {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Closed g h M B P D → F.Paint g h M B P D
  cut_zero {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Closed g h M B P D → F.cut B = 0
  exists_last {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Paint g h M B P D → ∃ p ∈ D \ P, p ∈ closure B ∧ p ∉ B
  visible_of_chron {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Paint g h M B P D →
    ∀ ⦃x p⦄, p ∈ D \ P → p ∈ closure B → h.Chron D x p → h.Visible M B x
  end_spec {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Paint g h M B P D → h.GH B → F.End g h M B P D
  visible {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Closed g h M B P D →
    ∀ ⦃x y⦄, y ∈ P ∩ frontier M → g.Chron P x y → h.Visible M B x
  noWeakTrap {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Closed g h M B P D → h.GH B → g.Vacuum ∞ M →
    (∀ x ∈ M, h.Visible M B x) → g.NoWeakTrap M
  arrivals {N : Mfd 4} {F : Sky N} {g h : Lor N} {M B P D : Set N} :
    F.Paint g h M B P D → h.GH B →
    ∀ {a : ℝ} {γ : ℝ → Tangent N},
    a < 0 → g.GeoOn γ (Ioo a 0) →
    (∀ t ∈ Ioo a 0, (γ t).base ∈ M) →
    (∀ t ∈ Ioo a 0, g.IsCausal (γ t)) →
    (∀ t ∈ Ioo a 0, (γ t).vec ≠ 0) →
    (∀ t ∈ Ioo a 0, ∀ y ∈ P ∩ frontier M, g.Chron P (γ t).base y) →
    (∀ K, IsCompact K → K ⊆ P ∪ B → ∀ᶠ t in 𝓝[<] (0 : ℝ), (γ t).base ∉ K) →
    F.Arrivals g h M B a γ

namespace Closed
export API (paint cut_zero visible noWeakTrap)
end Closed

namespace Paint
export API (exists_last visible_of_chron end_spec arrivals)
end Paint

end Sky

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

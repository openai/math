module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution.PhysicalSolution
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalEmission
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalExtensions
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalTrappedSphere
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.PhysicalSettling
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Area.Base
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.CausalVariationDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews

/-!
# Physical solution: the clauses of A

For a single spacetime `s`, specified regularity index and news, and
position `b` on a segment (birth at `B`, contact at `C`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution

set_option autoImplicit false
open Set Filter
open scoped Topology

open SmoothBranching
open Physical.Area Physical.Area.Exact
variable (s : Solution)

/-- The per-spacetime conclusions (see also `Easy`). -/
structure Valid (j : ℕ) (f : News) (b B C : ℝ) : Prop where
  /-- Smooth maximal globally hyperbolic development; the surface data are those on σ. -/
  mg : s.g.MG s.R s.σ
  /-- Universal retarded solution (includes Minkowski condition for pulses). -/
  retarded : s.g.Retarded s.R f
  past : s.g.PastComplete s.R
  emission : Emission s.g s.R s.a s.γ
  attachment : s.sky.Valid s.g s.R (b < C)
  chart3 : ∀ x ∈ s.sky.scri, ∃ e, s.sky.Chart x e ∧ IsChart s.N 3 e
  extensions : DistinctExtensions s.g s.R (range s.σ) j
  visible_slice : ∃ S, Slice s.g s.R S ∧ S ⊆ s.sky.visible
  cofinal : Cofinal s.g s.R

  /-- Birth dichotomy -/
  visible : b ≤ B → s.R ⊆ s.sky.visible
  interior_black : B < b → (interior (s.sky.black s.R)).Nonempty

  middle_area : b ∈ Ioo B C → Growth s.g s.R (s.sky.horizon s.R)
  final_area : C ≤ b →
    ∃ L p, Settling L p s.g s.R s.sky (b = C) ∧ cutArea (kerrCut L p) < ⊤ ∧
      (⨆ S, ⨆ _ : Slice s.g s.R S, area s.g (S ∩ s.sky.horizon s.R)) = cutArea (kerrCut L p)

  finite : b < C → ∃ l : sph 2 → ℝ, Continuous l ∧ ∀ θ, s.sky.last θ = l θ
  complete : C ≤ b → s.sky.Complete

  first_light (x θ u) : s.sky.first x θ u → s.sky.light x (u, θ)
  /-- Every emitter event, and any event even earlier on its geodesic
  (or causally before it), is visible and has first arrivals at all angles. -/
  exposed : b ≤ C → ∀ d, ∀ t ∈ s.I d, ∀ x, s.g.Causal s.R x (s.emit d t) →
    x ∈ s.sky.visible ∧ ∀ θ, ∃ u, s.sky.first x θ u
  /-- Uniform approach: first arrivals eventually lie strictly above any
  compact cut. In the finite case use continuity and compactness to test
  at last minus any positive tolerance; in the complete case test constant cuts. -/
  approach : b ≤ C → ∀ d, ∀ K ⊆ s.sky.dom, IsCompact K →
    ∀ᶠ t in 𝓝[<] (0 : ℝ), ∀ p ∈ K, ∀ u, s.sky.first (s.emit d t) p.2 u → p.1 < u
  hidden : C < b → ∀ d, ∀ᶠ t in 𝓝[<] (0 : ℝ), s.emit d t ∈ s.sky.black s.R
  bounded : C < b → ∃ K : ℝ, ∀ x ∈ s.sky.visible, |s.g.kretsch x| ≤ K
  /-- The visible set (a past set containing a slice) is free from traps;
  in the last open phase a trapped sphere forms, entirely to the future of
  such a slice. -/
  safe : s.g.NoWeakTrap s.sky.visible
  trapped : C < b → ∃ i, TrappedSphere s.g s.R i ∧ range i ⊆ s.sky.black s.R

/-- Two further conclusions (to hold for `b` below or at `B` and on an
interval just above it). -/
structure Easy : Prop where
  no_trap : s.g.NoWeakTrap s.R
  incomplete : ∀ p, s.g.UnitTime p → BddAbove (s.g.life s.R p)

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Solution

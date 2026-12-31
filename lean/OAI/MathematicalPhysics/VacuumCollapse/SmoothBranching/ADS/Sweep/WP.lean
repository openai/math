module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Compact Sweep: main PDE contract for existence and stability

`WP` gives two results on the reduced PEC system from Basic.

* A germ result, for smooth data. Compatibility need only be given at the
  corner, in terms of formal solution jets.
* A perturbation theorem over a given compact set K, in nonstandard form.
  For the data, temporal gauge and guide it only needs high finite
  order, except that gauge and data should be
  smooth at the corner (bounds only at finite orders). Solves near
  a guide / approximate solution with O(σ) error. Stability in the sense
  that even if K is a large sweep, one still gets a solution O(σ)-close
  on it.

Importantly neither result requires data satisfying the Einstein constraints.
Also no sweep legality (spacelike advancing surfaces, domains of dependence,
etc.) is required — this is an existence result. It combines with the separate
propagation results (uniqueness and recovery of CEFE) on appropriate causal
development regions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE Set Filter Ultra
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ## Regularity and compatibility -/

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ambient smoothness in a neighborhood, even if equations etc. are
only considered in a tube. -/
def SmoothNear (f : E → F) (x : E) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

/-- Flat to all orders. -/
structure FlatAt (f : E → F) (x : E) : Prop where
  cd : ContDiffAt ℝ ∞ f x
  jets : ∀ k : ℕ, jnorm k f x = 0

/-- Extension through the boundary respects local regularity. -/
def Clean (s : Set E) (f : E → F) : Prop :=
  ∀ x ∈ s, ∀ k : ℕ∞ω, k ≤ ∞ →
    (∀ᶠ y in 𝓝[s] x, ContDiffWithinAt ℝ k f s y) →
    ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k f y

end

/-- Compatibility at one point of the corner. Formal PEC solution,
with flat boundary residual (extended by projection from the wall).
Typically used with `SmoothNear` of data and coefficients.

Threading at data is required separately (or, in perturbative use, follows
from closeness). -/
def Problem.Corner (P : Problem) (d : Drum) (b : V 3 → State) (x : V 3) : Prop :=
  ∃ u : V 4 → State,
    ContDiffAt ℝ ∞ u (tx 0 x) ∧
    FlatAt (fun y => u (tx 0 y) - b y) x ∧
    FlatAt (P.resid u) (tx 0 x) ∧
    FlatAt (P.gap d u ∘ d.retract) (tx 0 x)

/-- Coefficient and wall regularity. The time coefficient `P.a` default
requirement here is only C², but for WP we'll require more. -/
structure Problem.Nice (P : Problem) (d : Drum) (p : V 4) : Prop
    extends P.Valid d p where
  smooth_force : ∀ τ, SmoothNear P.force (p, τ)
  smooth_wall : p ∈ d.wall → SmoothNear P.shadow p

/-! ## Perturbation statement -/

/-- Nonstandard points infinitesimally near K and in the tube. For K
compact, internal conditions throughout this halo are the same as on
some fixed relative neighborhood. -/
structure Drum.Halo (d : Drum) (K : Set (V 4)) (p : Hy (V 4)) : Prop where
  mem : Ev (p ∈ d.tube)
  near : ∃ q ∈ K, Near (𝓝 q) p

/-- Robust threading test for a nonstandard coframe matrix. -/
def Robust (m : Hy (Mat 4 4)) : Prop :=
  ∃ m₀, Thread m₀ 0 ∧ Near (𝓝 m₀) m

/-- Cauchy problem inputs with guide.

All requirements are in the halo, so e.g. O(σ) errors correspond to
uniform O(σ) on some fixed neighborhood. Boundary residual only estimated
on the wall (after composing with projection to take tangential jets).
Corners require smoothness, but not on a fixed neighborhood.
-/
structure Trial (d : Drum) (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (b : Hy (V 3 → State)) (w : Hy (V 4 → State)) : Prop where
  compact : IsCompact K
  sub : K ⊆ d.tube
  pos : Ev (0 < σ)
  small : σ ≺ 1
  nice (p : Hy (V 4)) : d.Halo K p → Ev (P.Nice d p)
  α_bound : P.α ≲ 1
  c_bound : P.c ≲ 1
  a_bound (p : Hy (V 4)) : d.Halo K p → JetAt .base k 1 P.a p
  force_bound (p : Hy (V 4)) : d.Halo K p → ∀ τ : Hy ℝ, τ ≲ 1 → JetAt .base k 1 P.force (p, τ)
  shadow_bound (p : Hy (V 4)) : d.Halo K p → Ev (p ∈ d.wall) → JetAt .base k 1 P.shadow p
  bound (p : Hy (V 4)) : d.Halo K p → JetAt .base k 1 w p
  robust (p : Hy (V 4)) : d.Halo K p → Robust (P.cof w p)
  resid (p : Hy (V 4)) : d.Halo K p → JetAt .base (k-1) σ (P.resid w) p
  gap (p : Hy (V 4)) : d.Halo K p → Ev (p ∈ d.wall) →
    JetAt .base k σ (P.gap d w ∘ d.retract) p
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) →
    JetAt .base k σ (fun y => w (tx 0 y) - b y) x
  corner (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (x ∈ d.rim) →
    Ev (SmoothNear P.a (tx 0 x) ∧ SmoothNear b x ∧ P.Corner d b x)

/-- Additional smoothness option (no estimates). -/
structure Fine (d : Drum) (K : Set (V 4)) (P : Hy Problem)
    (b : Hy (V 3 → State)) : Prop where
  time (p : Hy (V 4)) : d.Halo K p → Ev (SmoothNear P.a p)
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (SmoothNear b x)

/-- A solution close to the guide. -/
structure Repair (d : Drum) (K : Set (V 4)) (k : ℕ) (σ : Hy ℝ) (P : Hy Problem)
    (b : Hy (V 3 → State)) (w u : Hy (V 4 → State)) : Prop where
  sol (p : Hy (V 4)) : d.Halo K p → Ev (P.Sol d u p)
  bottom (x : Hy (V 3)) : d.Halo K (tx 0 x) → Ev (u (tx 0 x) = b x)
  close (p : Hy (V 4)) : d.Halo K p → JetAt .base k σ (fun q => u q - w q) p
  clean : Ev (Clean d.tube u)
  smooth : Fine d K P b → ∀ p : Hy (V 4), d.Halo K p → Ev (SmoothNear u p)

/-- A sufficient derivative count for the perturbation theorem. -/
def price (k : ℕ) : ℕ := 10 * k + 1000

class WP : Prop where
  /-- Germ theorem at any compact part of the bottom. -/
  germ {d : Drum} {L : Set (V 3)} {P : Problem} {b : V 3 → State}
      (hL : IsCompact L) (hsub : L ⊆ d.base)
      (hg : ∀ x ∈ L, ∀ᶠ p in 𝓝[d.tube] (tx 0 x), P.Nice d p ∧ SmoothNear P.a p)
      (hb : ∀ x ∈ L, SmoothNear b x)
      (ht : ∀ x ∈ L, Thread ((b x).cof (P.a (tx 0 x))) 0)
      (hc : ∀ x ∈ L, ∀ᶠ y in 𝓝[d.rim] x, P.Corner d b y) :
      ∃ u : V 4 → State, ∀ x ∈ L,
        (∀ᶠ p in 𝓝[d.tube] (tx 0 x), P.Sol d u p ∧ SmoothNear u p) ∧
        (∀ᶠ y in 𝓝[d.base] x, u (tx 0 y) = b y)

  /-- Perturbative existence and stability over a compact set. -/
  solve {d : Drum} {K : Set (V 4)} {k : ℕ} {σ : Hy ℝ} {P : Hy Problem}
      {b : Hy (V 3 → State)} {w : Hy (V 4 → State)}
      (h : Trial d K (price k) σ P b w) :
      ∃ u : Hy (V 4 → State), Repair d K k σ P b w u

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

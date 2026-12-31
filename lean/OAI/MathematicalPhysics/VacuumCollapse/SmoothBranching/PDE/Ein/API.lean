module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein.ReduceLambda
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic

/-!
# Reduced Einstein evolution

`Λ` is the cosmological constant (take 0 for Λ-free forms).
This is the API used by the constructions (in particular Al and An). Its proof combines
general hyperbolic results with the identities of the Einstein reduction.

* `unique` (+ slab and germ convenience forms): uniqueness for the same reduced-equation
  residual, with domain of dependence computed in the **reference** metric.
* `vanish`: from zero gauge-constraint data (both value and gradient) derive vacuum by
  homogeneous propagation. To check the data on a horizontal slice see `CauchyAPI`.
* `vanish_nhds`: neighborhood version.
* `smooth_upgrade`: smooth propagation where the reduced equations hold.
* `solve_local`: local germ development for initial data on a slice.
* `solve_data`: evolve changed initial data tracking a regular reference, preserving
  the residual.
* `solve_smooth`: evolve tracking a *varying* reference, to smooth orders, at possibly
  varying scale.

Here `g` is the physical metric in coordinates with the first coordinate a time function;
`S` is a field of gauge settings, `C S g` the gauge constraint covector, `FΛ Λ S g` the residual.
All regularity on the propagation set (even closed) is ambient.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

set_option autoImplicit false

public section

open Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

class Evolution : Prop where
  /-- Domain of dependence uniqueness, as in Al2.1 (in particular for agreement on
  the protected region). -/
  unique (Λ : ℝ) {S : V 4 → Settings} {g g' : V 4 → Mat 4 4} {K B : Set (V 4)}
    (hS : ∀ x ∈ K, ContDiffAt ℝ 2 S x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 2 g x)
    (hg' : ∀ x ∈ K, ContDiffAt ℝ 2 g' x)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hs' : ∀ x ∈ K, Sliced (g' x))
    (hF : EqOn (FΛ Λ S g) (FΛ Λ S g') K)
    (hdep : Depends g K B)
    (hb : ∀ x ∈ K ∩ B, g x = g' x ∧ grad g x = grad g' x) :
    ∀ x ∈ K, g x = g' x ∧ grad g x = grad g' x

  unique_slab (Λ : ℝ) {S : V 4 → Settings} {g g' : V 4 → Mat 4 4} {I : Set ℝ} {τ : ℝ}
    (hI : I.OrdConnected) (hτ : τ ∈ I)
    (hS : ∀ x ∈ slab I, ContDiffAt ℝ 2 S x)
    (hg : ∀ x ∈ slab I, ContDiffAt ℝ 2 g x)
    (hg' : ∀ x ∈ slab I, ContDiffAt ℝ 2 g' x)
    (hs : ∀ x ∈ slab I, Sliced (g x))
    (hs' : ∀ x ∈ slab I, Sliced (g' x))
    (hF : EqOn (FΛ Λ S g) (FΛ Λ S g') (slab I))
    (hper : PerOn I g)
    (hd : slice g τ = slice g' τ)
    (he : slice (pd 0 g) τ = slice (pd 0 g') τ) :
    EqOn g g' (slab I)

  /-- Germ uniqueness, as used e.g. at gluing seams (Al2.3). -/
  unique_germ (Λ : ℝ) {S : V 4 → Settings} {g g' : V 4 → Mat 4 4} {τ : ℝ} {x : V 3}
    (hS : ContDiffAt ℝ 2 S (tx τ x))
    (hg : ContDiffAt ℝ 2 g (tx τ x))
    (hg' : ContDiffAt ℝ 2 g' (tx τ x))
    (hs : ∀ᶠ y in 𝓝 (tx τ x), Sliced (g y))
    (hs' : ∀ᶠ y in 𝓝 (tx τ x), Sliced (g' y))
    (hF : FΛ Λ S g =ᶠ[𝓝 (tx τ x)] FΛ Λ S g')
    (hd : slice g τ =ᶠ[𝓝 x] slice g' τ)
    (he : slice (pd 0 g) τ =ᶠ[𝓝 x] slice (pd 0 g') τ) :
    g =ᶠ[𝓝 (tx τ x)] g'

  /-- Constraint propagation as in Ha2.1 and Al2.1. -/
  vanish (Λ : ℝ) {S : V 4 → Settings} {g : V 4 → Mat 4 4} {K B : Set (V 4)}
    (hS : ∀ x ∈ K, ContDiffAt ℝ 2 S x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 g x)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hF : ∀ x ∈ K, FΛ Λ S g =ᶠ[𝓝 x] 0)
    (hdep : Depends g K B)
    (hb : ∀ x ∈ K ∩ B, C S g x = 0 ∧ grad (C S g) x = 0) :
    ∀ x ∈ K, C S g x = 0 ∧ grad (C S g) x = 0 ∧ Coord.ricci g x = Λ • g x

  vanish_nhds (Λ : ℝ) {S : V 4 → Settings} {g : V 4 → Mat 4 4} {K B : Set (V 4)}
    (hK : IsCompact K) (hB : IsClosed B)
    (hS : ∀ x ∈ K, ContDiffAt ℝ 2 S x)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 3 g x)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hF : ∀ x ∈ K, FΛ Λ S g =ᶠ[𝓝 x] 0)
    (hpast : ∀ x ∈ K, x ∉ B → PastStep g K x)
    (hb : ∀ x ∈ K ∩ B, C S g =ᶠ[𝓝 x] 0) :
    ∀ x ∈ K, ∀ᶠ y in 𝓝 x, C S g y = 0 ∧ Coord.ricci g y = Λ • g y

  /-- Smooth propagation as in Aj2.3 / Al2.3. -/
  smooth_upgrade (Λ : ℝ) {S : V 4 → Settings} {g : V 4 → Mat 4 4} {K B : Set (V 4)}
    (hK : IsCompact K) (hB : IsClosed B)
    (hS : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ S y)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 22 g x)
    (hs : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Sliced (g y))
    (hF : ∀ x ∈ K, FΛ Λ S g =ᶠ[𝓝 x] 0)
    (hpast : ∀ x ∈ K, x ∉ B → PastStep g K x)
    (hb : ∀ x ∈ K ∩ B, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y

  /-- Evolution near a regular reference over an open slab containing the initial time,
  with the *same* residual (thus an exact reduced solution wherever the reference is).
  As in Al2.1, here preserving the unnormalized residual. The level estimates have one
  additional reference derivative compared with what is propagated. No restriction
  on slab length (smallness radius determined after fixing the reference and slab).
  Periodic spatial coordinates.
  -/
  solve_data (Λ : ℝ) {m : ℕ} (hm : 10 ≤ m) {a b τ : ℝ} (hτ : τ ∈ Ioo a b)
    {S : V 4 → Settings} {g : V 4 → Mat 4 4} {bS bg : ℝ} {K : Set (Mat 4 4)}
    (hS : HFull (m + 2) (Ioo a b) S bS)
    (hg : HFull (m + 2) (Ioo a b) g bg)
    (hK : IsCompact K) (hs : ∀ A ∈ K, Sliced A)
    (hrange : MapsTo g (slab (Ioo a b)) K) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℝ, 0 < L ∧
      ∀ {r : ℝ}, r ≤ δ → ∀ {d e : V 3 → Mat 4 4},
        HBall (m + 1) (d - slice g τ) r →
        HBall m (e - slice (pd 0 g) τ) r →
        (∀ x, (d x).IsSymm) → (∀ x, (e x).IsSymm) →
        ∃ g' : V 4 → Mat 4 4,
          HFull (m + 1) (Ioo a b) (g' - g) (L * r) ∧
          (∀ x ∈ slab (Ioo a b), Sliced (g' x)) ∧
          EqOn (FΛ Λ S g') (FΛ Λ S g) (slab (Ioo a b)) ∧
          slice g' τ = d ∧ slice (pd 0 g') τ = e

  /-- Smooth tracking version for varying settings/reference. Solve with data and residual
  differing from those of the reference by `o(t)` in `C^(n + 10)`; the solution then differs
  from the reference by `o(t)` in `C^n`. Used in place of differentiating the flow in An3
  (`n = ∞`). On any smaller slab, the *same* solution works to every finite order ≤ `n`.
  Scale `t` is bounded
  and nonzero; it is allowed but not required to tend to zero. Periodic spatial coordinates.
  -/
  solve_smooth (Λ : ℝ) {n m : ℕ∞ω} (hn : 10 ≤ n) (hn' : n ≤ ∞) (hm : m = ∞ ∨ m = n)
    {ι : Type} {l : Filter ι} {I : Set ℝ} (hI : IsOpen I)
    {a b τ : ℝ} (hsub : Icc a b ⊆ I) (hτ : τ ∈ Ioo a b)
    {S : ι → V 4 → Settings} {g r : ι → V 4 → Mat 4 4}
    {S₀ : V 4 → Settings} {g₀ : V 4 → Mat 4 4}
    (hS : TendsCOn (n + 10 + 1) l S S₀ (slab I))
    (hg : TendsCOn (n + 10) l g g₀ (slab I))
    (hs : ∀ x ∈ slab I, Sliced (g₀ x))
    {d e : ι → V 3 → Mat 4 4} {t : ι → ℝ} {bt : ℝ}
    (ht : ∀ᶠ i in l, t i ≠ 0 ∧ |t i| ≤ bt)
    (hd : TendsCOn (n + 10) l (fun i => (t i)⁻¹ • (d i - slice (g i) τ)) 0 univ)
    (he : TendsCOn (n + 10) l (fun i => (t i)⁻¹ • (e i - slice (pd 0 (g i)) τ)) 0 univ)
    (hr : TendsCOn (n + 10) l (fun i => (t i)⁻¹ • (r i - FΛ Λ (S i) (g i))) 0 (slab I))
    (hS' : ∀ᶠ i in l, PerOn I (S i) ∧ ContDiffOn ℝ (m + 1) (S i) (slab I))
    (hg' : ∀ᶠ i in l, PerOn I (g i) ∧ ∀ x ∈ slab I, (g i x).IsSymm)
    (hd' : ∀ᶠ i in l, IsPeriodic (d i) ∧ ContDiff ℝ m (d i) ∧ ∀ x, (d i x).IsSymm)
    (he' : ∀ᶠ i in l, IsPeriodic (e i) ∧ ContDiff ℝ m (e i) ∧ ∀ x, (e i x).IsSymm)
    (hr' : ∀ᶠ i in l, PerOn I (r i) ∧ ContDiffOn ℝ m (r i) (slab I) ∧
      ∀ x ∈ slab I, (r i x).IsSymm) :
    ∃ u : ι → V 4 → Mat 4 4,
      TendsCOn n l (fun i => (t i)⁻¹ • (u i - g i)) 0 (slab (Ioo a b)) ∧
      ∀ᶠ i in l, PerOn (Ioo a b) (u i) ∧ ContDiffOn ℝ m (u i) (slab (Ioo a b)) ∧
        (∀ x ∈ slab (Ioo a b), Sliced (u i x)) ∧
        EqOn (FΛ Λ (S i) (u i)) (r i) (slab (Ioo a b)) ∧
        slice (u i) τ = d i ∧ slice (pd 0 (u i)) τ = e i

  /-- Local development with data given by the first jet of a reference. -/
  solve_local (Λ : ℝ)
    {n : ℕ∞ω} (hn : 10 ≤ n) (hn' : n ≤ ∞)
    {S : V 4 → Settings} {g : V 4 → Mat 4 4} {x : V 4}
    (hS : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 10 + 1) S y)
    (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 12) g y)
    (hsym : ∀ᶠ y in 𝓝 x, (g y).IsSymm)
    (hs : Sliced (g x)) :
    ∃ u : V 4 → Mat 4 4, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ n u y ∧ Sliced (u y) ∧ FΛ Λ S u y = 0 ∧
        (y 0 = x 0 → u y = g y ∧ grad u y = grad g y)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Ein

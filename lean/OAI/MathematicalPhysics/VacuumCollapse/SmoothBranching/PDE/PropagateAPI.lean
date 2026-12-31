module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Wave.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SlabDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Finite speed API

Finite propagation and uniqueness for waves (both time directions).
For a compact time slab use `Wave.slab_unique` (periodic); for germ
uniqueness use `Wave.local_unique`. For a general closed set of dependence,
`Wave.unique` gives pointwise first-jet uniqueness right up to the boundary,
without strict margins in the limiting wave speeds; with germ hypotheses,
`Wave.nhds_unique` propagates germ uniqueness. For a homogeneous linear wave,
or a wave inequality, use `Depends.zero`, with domain-of-dependence lemmas
`Depends.compact`, `Depends.slab` etc.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

set_option autoImplicit false

open Set Filter Topology
open scoped Matrix.Norms.Elementwise

class FinitePropagation : Prop where
  /-- Linear wave uniqueness, from a norm inequality.
  Data assumption only pointwise on the indicated boundary. -/
  zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {g : V 4 → Mat 4 4} {K B : Set (V 4)} {u : V 4 → E}
    (h : Depends g K B)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (hs : ∀ x ∈ K, Sliced (g x))
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x)
    {c : V 4 → ℝ} (hc : ContinuousOn c K)
    (hr : ∀ x ∈ K, ‖wavePrincipal (g x)⁻¹ u x‖ ≤ c x * ‖(u x, grad u x)‖)
    (hb : ∀ x ∈ K ∩ B, u x = 0 ∧ grad u x = 0) :
    ∀ x ∈ K, u x = 0 ∧ grad u x = 0

  /-- A small dependence neighborhood inside an arbitrary neighborhood. -/
  germ {g : V 4 → Mat 4 4} {x : V 4}
    (hg : ContinuousAt g x) (hs : Sliced (g x))
    {U : Set (V 4)} (hU : U ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ U ∧ Depends g K {y | y 0 = x 0}

  /-- Localization to any neighborhood and sufficiently close earlier slice. -/
  localize {g : V 4 → Mat 4 4} {K : Set (V 4)}
    (hK : IsClosed K) {x : V 4} (hx : x ∈ K)
    (hg : ContinuousAt g x) (hs : Sliced (g x))
    (hp : ∀ᶠ y in 𝓝 x, y ∈ K → PastStep g K y)
    {U : Set (V 4)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ a in 𝓝[<] (x 0), ∃ L, IsCompact L ∧ x ∈ L ∧ L ⊆ K ∩ U ∧ Depends g L {y | y 0 = a}

  /-- Stability under thickening. See `nhds_unique`. -/
  nhds {g : V 4 → Mat 4 4} {K B : Set (V 4)}
    (h : Depends g K B) (hB : IsClosed B)
    (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g x)
    (hs : ∀ x ∈ K, Sliced (g x))
    {U V' : Set (V 4)} (hU : ∀ x ∈ K, U ∈ 𝓝 x) (hV : ∀ x ∈ K ∩ B, V' ∈ 𝓝 x) :
    ∃ L, (∀ x ∈ K, L ∈ 𝓝 x) ∧ L ⊆ U ∧ Depends g L V'

  /-- Quasilinear uniqueness. The step condition is with respect to the metric
  of u; no assumption on the second cone's relative position is required. -/
  unique {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E) {p : V 4 → P} {u v : V 4 → E}
    {K B : Set (V 4)} (h : Depends (W.metric p u) K B)
    (hp : ∀ x ∈ K, ContDiffAt ℝ 1 p x)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ K, ContDiffAt ℝ 2 v x)
    (hdu : ∀ x ∈ K, (p x, u x) ∈ W.dom)
    (hdv : ∀ x ∈ K, (p x, v x) ∈ W.dom)
    (hr : EqOn (W.resid p u) (W.resid p v) K)
    (hb : ∀ x ∈ K ∩ B, u x = v x ∧ grad u x = grad v x) :
    ∀ x ∈ K, u x = v x ∧ grad u x = grad v x

  /-- Germ propagation, by thickening. -/
  nhds_unique {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E) {p : V 4 → P} {u v : V 4 → E}
    {K B : Set (V 4)} (h : Depends (W.metric p u) K B) (hB : IsClosed B)
    (hp : ∀ x ∈ K, ContDiffAt ℝ 1 p x)
    (hu : ∀ x ∈ K, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ K, ContDiffAt ℝ 2 v x)
    (hdu : ∀ x ∈ K, (p x, u x) ∈ W.dom)
    (hdv : ∀ x ∈ K, (p x, v x) ∈ W.dom)
    (hr : ∀ x ∈ K, W.resid p u =ᶠ[𝓝 x] W.resid p v)
    (hb : ∀ x ∈ K ∩ B, u =ᶠ[𝓝 x] v) :
    ∀ x ∈ K, u =ᶠ[𝓝 x] v

  /-- Local uniqueness at an initial point. -/
  local_unique {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E) {p : V 4 → P} {u v : V 4 → E}
    {x : V 4}
    (hp : ContDiffAt ℝ 1 p x)
    (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x)
    (hdu : (p x, u x) ∈ W.dom)
    (hdv : (p x, v x) ∈ W.dom)
    (hr : W.resid p u =ᶠ[𝓝 x] W.resid p v)
    (h0 : slice u (x 0) =ᶠ[𝓝 (sp x)] slice v (x 0))
    (h1 : slice (pd 0 u) (x 0) =ᶠ[𝓝 (sp x)] slice (pd 0 v) (x 0)) :
    u =ᶠ[𝓝 x] v

  /-- Uniqueness on a slab (u periodic). -/
  slab_unique {P E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Wave P E) {p : V 4 → P} {u v : V 4 → E}
    {I : Set ℝ} (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I)
    (hp : ∀ x ∈ slab I, ContDiffAt ℝ 1 p x)
    (hu : ∀ x ∈ slab I, ContDiffAt ℝ 2 u x)
    (hv : ∀ x ∈ slab I, ContDiffAt ℝ 2 v x)
    (hdu : ∀ x ∈ slab I, (p x, u x) ∈ W.dom)
    (hdv : ∀ x ∈ slab I, (p x, v x) ∈ W.dom)
    (hpp : ∀ t ∈ I, IsPeriodic (slice p t))
    (hup : ∀ t ∈ I, IsPeriodic (slice u t))
    (hr : EqOn (W.resid p u) (W.resid p v) (slab I))
    (h0 : slice u a = slice v a)
    (h1 : slice (pd 0 u) a = slice (pd 0 v) a) :
    ∀ x ∈ slab I, u x = v x ∧ grad u x = grad v x

  /-- On any interval, with spatial periodicity. -/
  slab {g : V 4 → Mat 4 4} {I : Set ℝ}
    (hI : I.OrdConnected) {a : ℝ} (ha : a ∈ I)
    (hg : ContinuousOn g (slab I))
    (hs : ∀ x ∈ slab I, Sliced (g x))
    (hp : ∀ t ∈ I, IsPeriodic (slice g t)) :
    Depends g (slab I) {x | x 0 = a}

namespace Depends
export FinitePropagation (zero germ localize nhds slab)
end Depends

namespace Wave
export FinitePropagation (unique nhds_unique local_unique slab_unique)
end Wave

/-- Slice-data convenience lemma: the full first jet agrees. -/
lemma eq_jet_of_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : V 4 → E} {x : V 4}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x)
    (h : slice u (x 0) =ᶠ[𝓝 (sp x)] slice v (x 0))
    (h' : pd 0 u x = pd 0 v x) :
    u x = v x ∧ grad u x = grad v x := by
  refine ⟨by simpa only [slice_sp] using h.eq_of_nhds, ?_⟩
  funext i
  change pd i u x = pd i v x
  refine Fin.cases h' (fun j => ?_) i
  rw [← tx_sp x] at hu hv ⊢
  rw [← pd_tx_right hu, ← pd_tx_right hv]
  exact congrFun (grad_congr h) j

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE

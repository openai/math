module

public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace OAI.MathematicalPhysics.NewtonianGravity.Symp

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth symplectic embedding of a convex patch, defined on a neighborhood.
Empty or thin patches also allowed. It suffices to check injectivity on the compact patch
itself; with Ω symplectic in finite dimension this implies injectivity on a neighborhood. -/
structure PatchEmb (Ω : Bil E) (K : Set E) (f : E → E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  smooth : ∀ᶠ x in 𝓝ˢ K, ContDiffAt ℝ ∞ f x
  injOn : K.InjOn f
  preserves : ∀ᶠ x in 𝓝ˢ K, Preserves Ω Ω (fderiv ℝ f x)

/-- Symplectic embeddings of patches, with disjoint images. -/
structure Patches (Ω : Bil E) (K : ι → Set E) (f : ι → E → E) : Prop where
  patch (i) : PatchEmb Ω (K i) (f i)
  disjoint : Pairwise fun i j => Disjoint (f i '' K i) (f j '' K j)

/-- Symmetry of a family of patches, used with σ a symplectic involution and ρ an
involution on the indices. -/
structure PatchesSym (σ : E →L[ℝ] E) (ρ : ι → ι) (K : ι → Set E) (f : ι → E → E) :
    Prop where
  mapsTo (i) : MapsTo σ (K i) (K (ρ i))
  equivariant (i) : ∀ᶠ x in 𝓝ˢ (K i), f (ρ i) (σ x) = σ (f i x)

/-- Composition closure of a set of maps (e.g. words). -/
def ClosedComp {X : Type*} (S : Set (X → X)) : Prop :=
  ∀ ⦃f g⦄, f ∈ S → g ∈ S → f ∘ g ∈ S

/-- Smooth approximation on compact sets. -/
def InClosure (S : Set (E → E)) (f : E → E) : Prop :=
  ∃ W : ℕ → E → E, (∀ n, W n ∈ S) ∧ CConvOn ∞ atTop univ W f

/-- Smooth symplectic map and its inverse, both in `InClosure`. Smoothness is implicit in
`InClosure`. -/
structure Reversible (Ω : Bil E) (S : Set (E → E)) (f g : E → E) : Prop where
  forward : InClosure S f
  backward : InClosure S g
  left_inv : Function.LeftInverse g f
  right_inv : Function.RightInverse g f
  preserves (x) : Preserves Ω Ω (fderiv ℝ f x)

/-- Concretely available infinitesimal Hamiltonian: realized as the velocity at zero
of a path starting at the identity, through (globally defined) symplectic maps,
with both directions smoothly approximable by S.

In particular, one can check this using a complete Hamiltonian flow, with approximation
needed only on compact sets. -/
def Velocity (Ω : Bil E) (S : Set (E → E)) (H : E → ℝ) : Prop :=
  ContDiff ℝ ∞ H ∧
    ∃ f : ℝ → E → E, ContDiff ℝ ∞ (Function.uncurry f) ∧ f 0 = id ∧
      (∀ x, HasDerivAt (fun t => f t x) (ham (fun _ => Ω) H x) 0) ∧
        ∀ t, ∃ g, Reversible Ω S (f t) g

/-- Availability rules for generating Hamiltonians from elementary velocities. -/
inductive Available (Ω : Bil E) (S : Set (E → E)) : (E → ℝ) → Prop where
  | const (c : ℝ) : Available Ω S (fun _ => c)
  | velocity {H} : Velocity Ω S H → Available Ω S H
  | add {H K} : Available Ω S H → Available Ω S K → Available Ω S (H + K)
  | smul {H} (c : ℝ) : Available Ω S H → Available Ω S (c • H)
  | bracket {H K} :
      Available Ω S H → Available Ω S K → Available Ω S (poisson (fun _ => Ω) H K)
  | comp {H f g} : Available Ω S H → Reversible Ω S f g → Available Ω S (H ∘ f)

/-- Availability for symmetrized powers of linear forms. -/
def Generates (Ω : Bil E) (S : Set (E → E)) (σ : E →L[ℝ] E) : Prop :=
  ∀ (a : E →L[ℝ] ℝ) (n : ℕ), Available Ω S (fun x => a x ^ n + a (σ x) ^ n)

/-- General simultaneous equivariant approximation result. Given a symplectic involution,
two equivariant lists of patches, and infinitesimal generation by S, approximate the change
between the lists to arbitrary smooth accuracy by a *single* map from S. -/
structure EquivApprox : Prop where
  approx {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [Finite ι]
      {Ω : Bil E} {S : Set (E → E)} {σ : E →L[ℝ] E} {ρ : ι → ι}
      {K : ι → Set E} {f g : ι → E → E}
      (hΩ : IsSymp Ω) (hσ : Preserves Ω Ω σ) (hσ₂ : Function.Involutive σ)
      (hρ : Function.Involutive ρ)
      (hS : ClosedComp S) (hid : InClosure S id) (hgen : Generates Ω S σ)
      (hf : Patches Ω K f) (hg : Patches Ω K g)
      (hfσ : PatchesSym σ ρ K f) (hgσ : PatchesSym σ ρ K g) :
      ∃ W : ℕ → E → E, (∀ n, W n ∈ S) ∧
        ∀ i, CConvOn ∞ atTop (K i) (fun n => W n ∘ f i) (g i)

theorem patchesSym_one (K : ι → Set E) (f : ι → E → E) :
    PatchesSym 1 id K f where
  mapsTo _ _ hx := hx
  equivariant _ := Eventually.of_forall fun _ => rfl

theorem EquivApprox.approx_one (ha : EquivApprox)
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {Ω : Bil E} {S : Set (E → E)} {K : ι → Set E} {f g : ι → E → E}
    (hΩ : IsSymp Ω) (hS : ClosedComp S) (hid : InClosure S id) (hgen : Generates Ω S 1)
    (hf : Patches Ω K f) (hg : Patches Ω K g) :
    ∃ W : ℕ → E → E, (∀ n, W n ∈ S) ∧
      ∀ i, CConvOn ∞ atTop (K i) (fun n => W n ∘ f i) (g i) :=
  ha.approx hΩ (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) hS hid hgen hf hg
    (patchesSym_one K f) (patchesSym_one K g)

end OAI.MathematicalPhysics.NewtonianGravity.Symp

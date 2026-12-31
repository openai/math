module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.More

/-!
# Tools for smooth families of weak distributions

To work with smoothly parametrized distribution families, we also work with
smooth families of tests (jointly smooth) and families of smooth functions
(with bounds on each compactum).

For distributions in our finite-dimensional setting, scalar tests: on an
open box of parameters × space, `ParamAction`
describes actions directly on tests. `PWOn` for representatives yields this
both for prelimit distributions (uniformity extending over the sequence)
and for the limit. We can go back from the action to representatives
by mollification.

Main API: `Weak/Action`, `Weak/Param`, `Weak/Moll`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

set_option autoImplicit false

open MeasureTheory

open Filter Topology

/-- Convenience abbreviation for downstream modules
(to help elaboration performance with these section variables). -/
abbrev FDReal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  FiniteDimensional ℝ E

variable {E V P A ι κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Smooth family of tests with support in a common test compactum. -/
structure TestFamily (s : Set P) (D : Set E) (φ : P × E → V) : Prop where
  smooth : COn ⊤ φ (s ×ˢ Set.univ)
  supp : ∃ S, IsCompact S ∧ S ⊆ D ∧ ∀ p ∈ s, ∀ x, φ (p, x) ≠ 0 → x ∈ S

variable [Axes P κ]

/-- Smooth family with bounds through each order uniform on compacta. -/
structure UniformOn (s : Set P) (f : A → P → V) : Prop where
  smooth (a : A) : COn ⊤ (f a) s
  bd {S} : IsCompact S → S ⊆ s → ∀ w, ∃ C, ∀ (a : A), ∀ p ∈ S, ‖pds w (f a) p‖ ≤ C

def UniformAt (f : A → P → V) (p : P) : Prop :=
  ∃ s ∈ 𝓝 p, UniformOn s f

/-- A varying family of distributions. Smoothness and bounds required on
the result of evaluating on each fixed test. Use on open product domains. -/
structure ParamAction [Axes E ι] (s : Set P) (D : Set E)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : A → P → (E → V) → W) : Prop where
  action (a : A) {p} : p ∈ s → Action D (L a p)
  uniform {φ} : Test D φ → UniformOn s (fun a p => L a p φ)

variable [MeasureSpace E]

/-- Validity at every point of the box. -/
def PWOn (u : A → 𝒲 (P × E → V)) (s : Set P) (D : Set E) : Prop :=
  ∀ p ∈ s, ∀ x ∈ D, PWAt u p x

def WEqOn (u v : 𝒲 (E → V)) (D : Set E) : Prop :=
  ∀ x ∈ D, WEq u v x

/-- Family of representatives built on a common spatial domain. -/
def mollFamily (D : Set E) (L : A → P → (E → ℝ) → V) :
    A → 𝒲 (P × E → V) :=
  fun a => fun z => moll D (L a z.1) z.2

/-- Re-regularize each family member by mollification of its distribution.
Use on open product domains. -/
def renew (D : Set E) (u : A → 𝒲 (P × E → V)) :=
  mollFamily D (fun a p => pair (fun x => u a (p, x)))

/-- Pointwise reading of smooth representatives by limit. -/
def wread {X : Type} (u : 𝒲 (X → V)) (x : X) : V :=
  wlim (u x)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak

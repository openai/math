module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Point.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# A single sort as input

`Seed.Laws` lists input axioms explicitly. We use `Point.Pre.stable`
and `Point.Pre.equivar`, the same as `E.Stable` and `E.Equivar` but
with respect to an arbitrary monoid in place of a point.

`Point.Germination` is the principle asserting any seed
admits a lift to a point.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open Set

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Point

open Filter

namespace Seed

/-- Split variables. -/
def split {D ι κ : Type} (x : ι ⊕ κ → D) : (ι → D) × (κ → D) :=
  (x ∘ Sum.inl, x ∘ Sum.inr)

open Pre (stable equivar)

/-- Input entropy laws on finite powers of one sort `D`. -/
structure Laws (M D : Type) [Monoid M] [MulAction M D]
    (h : {ι : Type} → [Finite ι] → Set (ι → D) → Set (ι → D) → ℝ≥0∞) : Prop where
  mono {ι : Type} [Finite ι] {A A' B B' : Set (ι → D)} :
    stable M A → stable M A' → stable M B → stable M B' →
    A ⊆ A' → B' ⊆ B → h A B ≤ h A' B'
  self {ι : Type} [Finite ι] {A : Set (ι → D)} :
    stable M A → h A A = 0
  empty {ι : Type} [Finite ι] {A : Set (ι → D)} :
    stable M A → A.Nonempty → h A ∅ = ⊤
  inter {ι : Type} [Finite ι] {A B C : Set (ι → D)} :
    stable M A → stable M B → stable M C →
    h A (B ∩ C) ≤ h A B + h (A ∩ B) C
  union {ι : Type} [Finite ι] {A B C : Set (ι → D)} :
    stable M A → stable M B → stable M C →
    h (A ∪ B) C ≤ max (h A C) (h B C)
  preimage {ι κ : Type} [Finite ι] [Finite κ] {A : Set (ι → D)} {B : Set (κ → D)}
      {f : (ι → D) → κ → D} :
    stable M A → stable M B → equivar M f →
    h A (f ⁻¹' B) = h (f '' A) B
  chain {ι κ : Type} [Finite ι] [Finite κ]
      {A U : Set (ι → D)} {B : Set (κ → D)} {T : Set ((ι → D) × (κ → D))} :
    stable M A → stable M B → stable M U → stable M T →
    A.Nonempty → B.Nonempty → h A U ≠ ⊤ →
    h A (Prod.fst '' T) + h B (Prod.snd '' (T ∩ Prod.fst ⁻¹' U)) ≤
      h (split ⁻¹' (A ×ˢ B)) (split ⁻¹' T)

end Seed

/-- Single-sort input model. -/
structure Seed where
  M : Type
  D : Type
  [inst : Monoid M]
  [action : MulAction M D]
  [inh : Nonempty D]
  h : {ι : Type} → [Finite ι] → Set (ι → D) → Set (ι → D) → ℝ≥0∞
  laws : Seed.Laws M D h

namespace Seed

attribute [instance] inst action inh

/-- A lift realizes the sort on a point; elements represented by germs.
Invariant predicates lift to compact predicates, projection formulas and
costs preserved. -/
structure Lift (S : Seed) where
  target : Point
  X : Type
  [action : MulAction target.M X]
  [inh : Nonempty X]
  stone : target.Stone X
  Ω : Type
  env : Filter Ω
  [neBot : env.NeBot]
  rep : X → Ω → S.D
  ext {x y} : (∀ᶠ ω in env, rep x ω = rep y ω) → x = y
  compact {ι : Type} [Finite ι] {A : Set (ι → S.D)} :
    Pre.stable S.M A → target.Compact {x : ι → X | ∀ᶠ ω in env, (fun i => rep (x i) ω) ∈ A}
  cost {ι : Type} [Finite ι] {A B : Set (ι → S.D)} :
    Pre.stable S.M A → Pre.stable S.M B →
    target.h {x : ι → X | ∀ᶠ ω in env, (fun i => rep (x i) ω) ∈ A}
      {x | ∀ᶠ ω in env, (fun i => rep (x i) ω) ∈ B} = S.h A B
  solve {ι κ : Type} [Finite ι] [Finite κ]
      (R : Set ((ι → S.D) × (κ → S.D))) (stable : Pre.stable S.M R) (x : ι → X) :
    (∀ᶠ ω in env, ∃ y, ((fun i => rep (x i) ω), y) ∈ R) →
    ∃ y : κ → X, ∀ᶠ ω in env, ((fun i => rep (x i) ω), (fun j => rep (y j) ω)) ∈ R

attribute [instance] Lift.action Lift.inh Lift.neBot

end Seed

/-- Every seed has a lift. -/
def Germination : Prop := ∀ S : Seed, Nonempty S.Lift

end OAI.NumberTheory.Langlands.BlochKato.TP.Point

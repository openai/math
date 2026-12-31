module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Synchronizing two directed junctions: interface

The synchronized factorization of `measurements:D:separate` (Paper 1), specialized
to two junctions, *both directed* and in opposite directions. This file has no
arithmetic hypotheses, rather presents the purely categorical data and result
(`Junction.Plan`, `Junction.HasPlans`) to expose the interface used with arithmetic
bundles.

Each junction is a channel carrying a wire W between two agents x and y. One
junction carries x→y (the x-output) and one y→x (the x-input). With input/output
baths U,V, its type is always U ⊗ W → V ⊗ W. The plain connection applies some q
to the bath and the identity on the wire. A route across the junction is a
two-step protocol. In one order (forward) we consume W into the intermediate
bath, then emit W. In the other we emit, then consume.

A plan expresses the plain connection across both junctions by a sum of terms,
each routing both junctions in sync: either both x-first, or both y-first.
Which agent consumes is specified by the direction. We allow small finite labels
D at the boundaries and between steps, and one error through tiny rank.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

open scoped Ac
open Real Filter

/-- Basic accounting for an API at C, here the additive category of bundles. -/
structure Caps (C : Ac.{0}) where
  /-- Rank of an object. -/
  rank : C → ℝ
  /-- Boundedness constraint, here absolute bound on slopes. -/
  tight : C → ℝ → Prop
  /-- Preservation criterion for the boundary map (no loss on a substantial part). -/
  good {U V : C} : Mor U V → Prop

variable {C : Ac.{0}}

/-- Moderate-wire requirement with bound `u`. -/
structure Caps.Wire (m : Caps C) (W : C) (u : ℝ) : Prop where
  pos : 0 < m.rank W
  log_le : |log (m.rank W)| ≤ u
  tight : m.tight W u

/-- Boundary bath and map. -/
structure Bath (C : Ac.{0}) where
  U : C
  V : C
  q : Mor U V

/-- Boundary bath bounds. -/
structure Bath.Valid (b : Bath C) (m : Caps C) (u : ℝ) : Prop where
  pos : 0 < m.rank b.U
  rank : m.rank b.V = m.rank b.U
  tightU : m.tight b.U u
  tightV : m.tight b.V u
  good : m.good b.q

/-- A morphism factors through a small object. -/
def Caps.Through (m : Caps C) {X Y : C} (f : Mor X Y) (r : ℝ) : Prop :=
  ∃ Z : C, m.rank Z ≤ r ∧ ∃ i : Mor X Z, ∃ j : Mor Z Y, f = i ≫ₐ j

variable [SemTensor C]

abbrev Channel (W U V : C) := Mor (U ⊗ₒ W) (V ⊗ₒ W)

/-- Carry W at the input to a consuming step only. -/
abbrev carry (W : C) : Bool → AF C C
  | false => tRight W
  | true => AF.id _

/-- Type of a step with given orientation. `false` consumes; `true` emits. -/
abbrev Step (W : C) (o : Bool) (U V : C) : Type :=
  Mor (carry W o U) (carry W (!o) V)

/-- Pair of steps, in forward (`false`) or reverse (`true`) order resp. -/
def pair {W U M V : C} : (o : Bool) → Step W o U M → Step W (!o) M V → Channel W U V
  | false, f, g => f ≫ₐ g
  | true, f, g => f ▷ₐ W ≫ₐ (tAssoc ..).hom ≫ₐ
      M ◁ₐ (tBraid W W).hom ≫ₐ (tAssoc ..).inv ≫ₐ g ▷ₐ W

/-- One junction in one order (forward `o = false`, reverse `o = true`).
Steps indexed by source, then target labels. -/
structure Route (D : Type) (o : Bool) (W U V : C) where
  M : C
  f : D → D → Step W o U M
  g : D → D → Step W (!o) M V

variable {D : Type} {o : Bool} {W U V : C}

/-- Channel map for boundary and middle indices d → e → a. -/
def Route.map (r : Route D o W U V) (d e a : D) : Channel W U V :=
  pair o (r.f d e) (r.g e a)

noncomputable def Route.delta (r : Route D o W U V) (m : Caps C) : ℝ :=
  log (m.rank r.M) - log (m.rank U)

/-- Bounds on intermediate bath. -/
structure Route.Valid (r : Route D o W U V) (m : Caps C) (u : ℝ) : Prop where
  pos : 0 < m.rank r.M
  delta_le : |r.delta m| ≤ u
  tight : m.tight r.M u

/-- Data of a plan with bins `B`, independent of bounds. `W₁` output, `W₂` input
(relative to x). Route order parameter `false` means x first. -/
structure Plan (B : Type) (W₁ W₂ : C) where
  D : Type
  [finite : Fintype D]
  [nonempty : Nonempty D]
  b₁ : Bath C
  b₂ : Bath C
  r₁ : (o : Bool) → B → Route D o W₁ b₁.U b₁.V
  r₂ : (o : Bool) → B → Route D (!o) W₂ b₂.U b₂.V
  err : D → D → Channel W₂ b₂.U b₂.V

attribute [instance] Plan.finite Plan.nonempty

open Classical in
/-- Requirements of the plan, with scale `n`, slack `ε`, error-rate `T`, bound `K`. -/
structure Plan.Valid {B : Type} [Fintype B] {W₁ W₂ : C} (p : Plan B W₁ W₂)
    (m : Caps C) (n : ℕ) (ε T K : ℝ) : Prop where
  card : (Fintype.card p.D : ℝ) ≤ exp (ε * n)
  b₁ : p.b₁.Valid m (K * n)
  b₂ : p.b₂.Valid m (K * n)
  r₁ (o b) : (p.r₁ o b).Valid m (K * n)
  r₂ (o b) : (p.r₂ o b).Valid m (K * n)
  balanced (o b) : |(p.r₁ o b).delta m + (p.r₂ o b).delta m| ≤ K
  through (d a) : m.Through (p.err d a) (m.rank p.b₂.U * exp (-T * n))
  identity {A : Type} [AddCommGroup A]
    (t : Channel W₁ p.b₁.U p.b₁.V →+ Channel W₂ p.b₂.U p.b₂.V →+ A)
    (d a : p.D) :
    (if d = a then t (p.b₁.q ▷ₐ W₁) (p.b₂.q ▷ₐ W₂) else 0) =
    (∑ i : Bool × B, ∑ e, t ((p.r₁ i.1 i.2).map d e a) ((p.r₂ i.1 i.2).map d e a))
      + t (p.b₁.q ▷ₐ W₁) (p.err d a)

/-- Synchronization property, the interface statement for directed junctions. The
finite set of bins and constant can depend on the parameters but not on `n`. -/
def HasPlans (m : Caps C) : Prop :=
  ∀ L ε T : ℝ, 0 < L → 0 < ε → 0 < T →
    ∃ (B : Type) (_ : Fintype B), ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ W₁ W₂ : C, m.Wire W₁ (L * n) → m.Wire W₂ (L * n) →
        ∃ p : Plan B W₁ W₂, p.Valid m n ε T K

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Junction

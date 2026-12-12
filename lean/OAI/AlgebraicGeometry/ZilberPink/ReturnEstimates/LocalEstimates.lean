module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Returns
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Sample
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.LocalTangent
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Records
public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.CostBounds
public import OAI.AlgebraicGeometry.ZilberPink.AG.Basic

/-!
# The main ReturnEstimates goals

Locus properties, exact graph sampling, and packets.
(Opposite packets are a separate goal `Opposite`.)
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open Nonstandard Period OAI.NumberTheory.Transcendence Groups Set

structure Bridges : Prop where
  /-- Existence of a capturing root chart. -/
  captures : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
    ∀ x : Space i, ∃ r : Chart i, Captures l r x
  /-- Projection formula for loci (= hulls of capturing charts).
  In particular uniqueness. -/
  projection : ∀ᵂ M, ∀ {i k : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
    ∀ (π : ★ (k.α → i.α)), ☆(Function.Injective π) →
    ∀ {x : Space i} {r}, Captures l r x →
    ∀ {y : Space k} {p}, Captures l p y → ☆(y = x ∘ π) →
      ☆(AG.zcl ((fun t => t ∘ π) '' r.hull x) = p.hull y)
  /-- Genericity, for standard budgets. -/
  records : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {l : Tier}, Strong l →
    ∀ {x : Space i} {r}, Captures l r x →
      ∀ {n : ★ ℕ}, Standard n → ☆(Records n x (r.hull x))

  /-- ReturnEstimates locus ⊆ tiny locus. -/
  inclusion : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
    ∀ {x : Space i} {r p}, Captures (.low u) r x → Captures (.tiny u) p x →
      ☆(r.hull x ⊆ p.hull x)
  /-- MatchedSample on an internal neighborhood in the tiny locus. -/
  twins : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
    ∀ {x : Space i} {r}, Captures (.tiny u) r x → Pays (.poly u) x →
      ∃ s : ★ ℝ, 0 < s ∧ ∀ y : Space i, ☆(y ∈ r.hull x ∧ dist y x < s) → MatchedSample u x y
  /-- Automorphism transport of tangent vectors of a tiny chart. -/
  transport : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
    ∀ {r : Chart i}, RootPay (.tiny u) r →
    ∀ (a : ★ ℂ ≃ₐ[tinyField u] ★ ℂ)
      {x y : Space i}, (∀ j, a (atIdx x j) = atIdx y j) →
    ∀ {v w : Space i}, (∀ j, a (atIdx v j) = atIdx w j) →
      (☆(v ∈ r.tan x) ↔ ☆(w ∈ r.tan y))
  tangent : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
    ∀ {x : Space i} {r}, Captures (.tiny u) r x →
      ∀ v : Space i, ☆(v ∈ r.tan x) ↔
        ∃ D : Derivation (tinyField u) (★ ℂ) (★ ℂ), ∀ j, D (atIdx x j) = atIdx v j

  /-- Exact graph sample for the instrument.
  Allow S and b specified by internal equality, for presentation flexibility. -/
  sample : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
    ∀ {A : InternalSystem}, ReadyArea A →
    ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
      ☆(InArea A.X π j r x) → RootPay (.poly u) r →
    ∀ {S : ★ (Set (i.α → ℂ))}, ☆(S = area A.X π j r x) →
    ∀ v : ★ (A.X.n → ℂ), Poly u ☆‖v‖ →
    ∀ {b : SpaceMap i (i.sum ☆(A.X.n))}, ☆(b = horizontal A.X π j v) →
      SampleInput u S b →
      ∃ y byVal, IsSample u S b y byVal

  /-- The aligned model with coarse returns; also fine returns
  if x poly and the chart captures its low locus. -/
  packets : ∀ᵂ M, ∀ {i : Ix}, StdArity i → ∀ {u : ★ ℝ}, Huge u →
    ∀ {A : InternalSystem}, ReadyArea A →
    ∀ {π : ★ (A.i → i.α)} {j : ★ A.X.patch} {r : Chart i} {x : Space i},
      ☆(InArea A.X π j r x) → RootPay (.low u) r →
    ∀ E : ★ (IntermediateField ℚ ℂ), ☆(FiniteDimensional ℚ E) →
      Subpower u ☆(Module.finrank ℚ E : ℝ) →
      ∃ D : ★ (RootModel i.α A.X), ☆(E ≤ D.Y.E) ∧ Returns A u π j r x D

  /-- Limited-cost finite hull: point has limited cost. -/
  small_point : ∀ᵂ M, ∀ {i : Ix}, StdArity i →
    ∀ {r : Chart i} {x : Space i}, RootPay .small r → ☆(x ∈ r.base) →
      ☆((r.hull x).Finite) → Pays .small x

end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

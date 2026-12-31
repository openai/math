module

public import OAI.NumberTheory.Langlands.RectangularProfile

/-!
# Testing aperture on pairs of legs

These are low-dependency tests on the intersection lengths `m`; the intended
meaning is
`m H f f' = len (sp_H (P f) ⊓ sp_H (P f'))` in a single sector, window [0,H].

* `PairApex`: upper bound on the excess length for one aligned pair, directness
  for a misaligned pair, and inclusion on a short depth interval in the
  aligned case.
* `MultiMatch`: the short-depth inclusion also for pooled labels. This additional
  datum is needed for sharp short depths for subfields in the toric systems.
* `DistantTest`: an imprecise shorter-depth comparison in either direction.
  Needed before exact aperture/price are known.

`ok` determines which **step profiles** to test (steps in time, intervals left-open
right-closed). It may impose support & age bounds, or just total mass < or ≤ width.
All increments are added to a step-profile base. The precise budget convention is:

* for an excess bound we require that the *joint* profile fits;
* for a depth inclusion we require each *alternative* fits (even if not jointly).

Here `r` is a rank multiplier, `L` a pitch and the contact coefficient `c j g g'` is
given at the source time 0; multiply by `exp x` at source time `x`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
open Set

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Finite G] [DiscreteTopology G]

/-- A single short leg: normally `0 < ℓ ≤ L`, `0 ≤ a`. -/
def leg (x ℓ : ℝ) (g : G) (a : ℝ) : Profile G :=
  Profile.colored x (x + ℓ) {g} a

/-- Two intervals are separated at all pitches. -/
def Separated (L x ℓ x' ℓ' : ℝ) : Prop :=
  ∀ y ∈ Ioc x (x + ℓ), ∀ j : ℤ, y + j * L ∉ Ioc x' (x' + ℓ')

/-- An upper bound `B` (per rank-multiplier) on excess intersection at all durations. -/
def BoundTest (r : ℝ) (ok : Profile G → Prop) (m : ℝ → Profile G → Profile G → ℝ)
    (a b : Profile G) (B : ℝ) : Prop :=
  ∀ f, f.Step → ok (f + a + b) →
    ∀ H, 0 ≤ H → m H (f + a) (f + b) ≤ H * (r * f.mass) + r * B

/-- Inclusion at short depths (formulated numerically). -/
def MatchTest (r : ℝ) (ok : Profile G → Prop) (m : ℝ → Profile G → Profile G → ℝ)
    (a b : Profile G) (depth : ℝ) : Prop :=
  ∀ f, f.Step → ok (f + a) → ok (f + b) →
    ∀ H, 0 ≤ H → H ≤ depth → H * (r * (f + a).mass) ≤ m H (f + a) (f + b)

/-- Local aperture tests on pairs. -/
structure PairApex (r L : ℝ) (c : ℤ → G → G → ℝ)
    (ok : Profile G → Prop) (m : ℝ → Profile G → Profile G → ℝ) : Prop where
  aligned (x ℓ : ℝ) (g h : G) (j : ℤ) (a b : ℝ) :
    0 < ℓ → ℓ ≤ L → (j ≠ 0 ∨ g ≠ h) → 0 ≤ a → 0 ≤ b →
    BoundTest r ok m (leg x ℓ g a) (leg (x + j * L) ℓ h b)
      (a * b * (ℓ / Nat.card G) * (Real.exp (x + ℓ) * c j g h))
  separated (x ℓ x' ℓ' : ℝ) (g h : G) (a b : ℝ) :
    0 < ℓ → ℓ ≤ L → 0 < ℓ' → ℓ' ≤ L → Separated L x ℓ x' ℓ' → 0 ≤ a → 0 ≤ b →
    BoundTest r ok m (leg x ℓ g a) (leg x' ℓ' h b) 0
  depth (x ℓ : ℝ) (g h : G) (j : ℤ) (a b : ℝ) :
    0 < ℓ → ℓ ≤ L → (j ≠ 0 ∨ g ≠ h) → 0 ≤ a → a ≤ b →
    MatchTest r ok m (leg x ℓ g a) (leg (x + j * L) ℓ h b) ((b - a) * (Real.exp x * c j g h))

/-- Width fit. -/
def Fits (w : ℝ) (f : Profile G) : Prop := f.mass ≤ w

/-- Strict width fit, with age and support limits. -/
def FitsThin (w x D M : ℝ) (f : Profile G) : Prop :=
  f.mass < w ∧ ∀ z, f z ≤ M ∧ (f z ≠ 0 → z.1.toAdd ∈ Ioc x (x + D))

/-- Right coset. Under inverted-label convention this groups embeddings
agreeing on the subfield fixed by `S`. -/
def pool (S : Subgroup G) (g : G) : Set G := {h | h * g⁻¹ ∈ S}

/-- Pooled contact coefficient, summing across a target pool. Used for
distinct pooled legs only. -/
def poolCoeff (c : ℤ → G → G → ℝ) (S : Subgroup G) (j : ℤ) (g h : G) : ℝ :=
  ∑' h' : pool S h, c j g h'

/-- Depth inclusion for pooled legs. -/
def MultiMatch (r L : ℝ) (c : ℤ → G → G → ℝ)
    (ok : Profile G → Prop) (m : ℝ → Profile G → Profile G → ℝ) : Prop :=
  ∀ (S : Subgroup G) (x ℓ : ℝ) (g h : G) (j : ℤ) (a b : ℝ),
    0 < ℓ → ℓ ≤ L → (j ≠ 0 ∨ g ∉ pool S h) → 0 ≤ a → a ≤ b →
    MatchTest r ok m (Profile.colored x (x + ℓ) (pool S g) a)
      (Profile.colored (x + j * L) (x + j * L + ℓ) (pool S h) b)
      ((b - a) * (Real.exp x * poolCoeff c S j g h))

/-- One-pitch comparisons with a controlled error in either direction. -/
def DistantTest (r L : ℝ) (φ : G) (ℓ a b C : ℝ)
    (m : ℝ → Profile G → Profile G → ℝ) : Prop :=
  ∀ (x : ℝ) (g : G) (H : ℝ), 0 ≤ H → H ≤ (b - a) * (Real.exp x * L) →
    let lower := H * (r * (a * (ℓ / Nat.card G))) - C * Real.exp x
    lower ≤ m H (leg x ℓ g a) (leg (x + L) ℓ (g * φ) b) ∧
    lower ≤ m H (leg x ℓ g b) (leg (x + L) ℓ (g * φ) a)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

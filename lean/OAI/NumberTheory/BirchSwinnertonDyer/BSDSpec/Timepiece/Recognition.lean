module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Enamel
public import Mathlib.RingTheory.LaurentSeries


noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece

open scoped LaurentSeries

namespace Recognition

universe u

/-- Laurent uniformizer. -/
def T (R : Type u) [CommRing R] : R⸨X⸩ := HahnSeries.single 1 1

/-- Order ≥ n. -/
def Lv {R : Type u} [CommRing R] (n : ℤ) (x : R⸨X⸩) : Prop :=
  ∀ i < n, x.coeff i = 0

/-- Order exactly n, with *unit* leading coefficient. -/
def Exact {R : Type u} [CommRing R] (n : ℤ) (x : R⸨X⸩) : Prop :=
  Lv n x ∧ IsUnit (x.coeff n)

/-- Parameter substitution of degree m (for m>0). Encoding continuity as a level condition;
equivalently an ordinary substitution, the parameter's image having positive order m with
unit leading coefficient. -/
structure Substitution {R : Type u} [CommRing R] (m : ℕ)
    (f : R⸨X⸩ →+* R⸨X⸩) : Prop where
  coeff (r) : f (HahnSeries.single 0 r) = HahnSeries.single 0 r
  shift {n x} : Lv n x → Lv (m * n) (f x)
  leading : Exact m (f (T R))

variable {p : Nat.Primes} (E : Enamel p) (W : Subgroup E.W)

/-- g acts with target level K, i.e. K ≤ gHg⁻¹, and has nonpositive Weil degree. -/
structure Arrow (g : E.W) (H K : E.Level) : Prop where
  acts : g ∈ W
  negative : E.k g ≤ 0
  restricts (k : E.J) : k ∈ K → ∃ h ∈ H, g⁻¹ * (k : E.W) * g = h

/-- For an arrow, first act by g, a substitution of degree p^(-k);
then transition to K, of degree the relative index (the index quotient is exact). -/
def degree (g : E.W) (H K : E.Level) : ℕ :=
  (p : ℕ) ^ (-E.k g).toNat * (K.toSubgroup.index / H.toSubgroup.index)

/-- Diagram, combining the transition and action into one map.
The values on non-arrows are unused. On a prime step σ can be any
representative of a generator. -/
structure Diagram (R : Type u) [CommRing R] where
  φ (g : E.W) (H K : E.Level) : R⸨X⸩ →+* R⸨X⸩
  parameter {g H K} : Arrow E W g H K → Substitution (degree E g H K) (φ g H K)
  composition {g H K f L} :
    Arrow E W g H K → Arrow E W f K L → ∀ x, φ (f*g) H L x = φ f K L (φ g H K x)
  trivial {σ : E.J} {H : E.Level} : σ ∈ H → ∀ x, φ σ H H x = x
  breaks {H K} (h : E.Step H K) {σ : E.J} (mem : σ ∈ H) (gen : σ ∉ K)
    {b} : E.Lower K σ b → Exact (b + 1) (φ σ K K (T R) - T R)

/-- Compatible embedding family. Equivariance includes transitions.
The embeddings must have exact orders on nonzero elements; also we ask that constants
go to constants (only requiring that they go to some constants).
`y` is determined by `x`; `E.twist g x` automatically belongs to L_K for an arrow. -/
structure Reads {R : Type u} [CommRing R] (D : Diagram E W R)
    (ι : ∀ H, E.layer H →+* R⸨X⸩) : Prop where
  valuation (H) (n : ℤ) (x : E.layer H) : E.Order H n x → Exact n (ι H x)
  constants (H) (x : E.layer H)
    (c : ∃ m : ℕ, 0 < m ∧ x ^ ((p : ℕ)^m) = x) :
    ∃ r, ι H x = HahnSeries.single 0 r
  equivariant {g H K} (h : Arrow E W g H K) (x : E.layer H) :
    ∃ y : E.layer K, ↑y = E.twist g x ∧ D.φ g H K (ι H x) = ι K y

end Recognition

open Recognition

universe u

/-- Every such diagram, with laws for the cyclotomic kernel
(and optionally larger Weil subgroup) in nonpositive degree, reads uniquely. -/
def Recognizes {p : Nat.Primes} (E : Enamel p) : Prop :=
  ∀ (W : Subgroup E.W), (∀ g, E.gal g • E.epsilon = E.epsilon → g ∈ W) →
  ∀ (R : Type u) [CommRing R] [Nontrivial R] [CharP R p] (D : Diagram E W R),
    ∃! ι, Reads E W D ι

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece

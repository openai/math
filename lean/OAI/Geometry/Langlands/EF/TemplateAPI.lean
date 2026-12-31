module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic

/-!
# Wire substitution template principle

All graphs here are directed pseudographs (loops, parallel edges ok); directions
are endpoint bookkeeping only. A geometric length comparison licenses an exact
dyadic identity of tensors with controlled supply widths. This is an interface
for EF; not a computational statement.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF
namespace Template

variable {V E D S : Type}

/-- Strings on edges. -/
abbrev Strings (x : E → ℕ) := ∀ e, Fin (x e) → Bool

/-- Strings on wire ends. -/
abbrev Pegs (x : E → ℕ) := ∀ e, Bool → Fin (x e) → Bool

def paired {x : E → ℕ} (s : Strings x) : Pegs x := fun e _ => s e

open Classical in
/-- Wire identity tensor. -/
def wireId {x : E → ℕ} (z : Pegs x) : ℤ :=
  if ∀ e, z e false = z e true then 1 else 0

def length (p : E → Bool → V) (x : E → ℕ) (d : V → V → ℝ) : ℝ :=
  ∑ᶠ e, x e * d (p e false) (p e true)

def Agree (p : E → Bool → V) (v : V) {x : E → ℕ} (z z' : Pegs x) : Prop :=
  ∀ e b, p e b = v → z e b = z' e b

variable (p : D → Bool → V) (q : S → Bool → V)

/-- On-site ternary gates. -/
structure Gates (x : D → ℕ) (y : S → ℕ) where
  table : V → Pegs x → Pegs y → ℤ
  bound (v a b) : |table v a b| ≤ 1
  agree {v a a' b b'} : Agree p v a a' → Agree q v b b' → table v a b = table v a' b'

variable {p q} in
def Gates.value {x : D → ℕ} {y : S → ℕ} (g : Gates p q x y) (a : Pegs x) : ℤ :=
  ∑ᶠ b, ∏ᶠ v, g.table v a (paired b)

/-- Exact expansion with at most one term for each exponent/width pair. -/
structure Packet (x : D → ℕ) where
  records : Finset (ℤ × (S → ℕ))
  gates (r : records) : Gates p q x r.val.2
  identity (a : Pegs x) :
    (wireId a : ℚ) = ∑ᶠ r, (2 : ℚ) ^ r.val.1 * ((gates r).value a : ℚ)

variable {I : Type}

def LengthTest (Has : (X : Type) → (X → X → ℝ) → Prop) (x : D → ℕ) (y : I → S → ℕ) : Prop :=
  ∀ d, Has V d → ∃ i, length p x d ≤ length q (y i) d

def Linked (L : Set S) : Prop :=
  ∀ f : V → Bool, (∀ e ∈ L, f (q e false) = f (q e true)) → ∀ u v, f u = f v

/-- Except at the two extreme exponents, supplying widths lie under an aggregate of
offers, with tiny extra width only on L. At the extremes only L edges are used,
with coarser cap. -/
structure Bounds (L : Set S) (y : I → S → ℕ) (C P K n : ℕ) (k : ℤ) (z : S → ℕ) : Prop where
  exp : k.natAbs ≤ P * n
  good : k.natAbs < P * n → ∃ f : Fin n → I,
    (∀ e, z e ≤ (∑ j, y (f j) e) + n / K) ∧ ∀ e ∉ L, z e ≤ ∑ j, y (f j) e
  width (e) : z e ≤ C * n
  bad : k.natAbs = P * n → ∀ e ∉ L, z e = 0

end Template

open Template

def TemplatePrinciple (Has : (X : Type) → (X → X → ℝ) → Prop) : Prop :=
  ∀ {V D S I : Type} [Finite V] [Finite D] [Finite S] [Finite I] [Nonempty I]
    (p : D → Bool → V) (q : S → Bool → V) (L : Set S), L.Nonempty → Linked q L →
    ∀ (x : D → ℕ) (y : I → S → ℕ), LengthTest p q Has x y →
    ∀ U : ℕ, (∀ i, (∑ᶠ e, y i e) ≤ U) →
    ∀ P K : ℕ, 0 < P → 0 < K →
    ∃ c > 0, ∀ n > 0, c ∣ n →
    ∀ x' : D → ℕ, (∀ e, x' e ≤ n * x e) →
    ∃ t : Packet p q x', ∀ r ∈ t.records,
      Bounds L y (2 * (∑ᶠ e, x e) + U + 2) P K n r.1 r.2

end OAI.Geometry.Langlands.EF

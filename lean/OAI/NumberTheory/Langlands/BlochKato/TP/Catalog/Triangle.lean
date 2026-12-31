module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.FusionDefs

/-!
# Triangular catalogs

Structure on a pair catalog allowing seam cuts to be described by
intersections of single triangles between unary chains, with dilation.
The decomposition condition allows this also for a depth varied
as the positive linear combination of two fixed depths.
-/

@[expose] public section
noncomputable section
open scoped NNReal

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

variable {D P : Type*}
variable [AddCommMonoid D] [SMul ℝ≥0 D]
variable [AddCommGroup P] [Lattice P] [SMul ℝ≥0 P]
variable (c : Catalog D P)

/-- Auxiliary pairs. A pair (x,y) supplies tests from all shares
s,t ≥ 0 with s+t<1, by scaling x and y respectively.

To decompose pairs for depth d+e, we test any fusing predicate H on pairs.
It suffices to test H x y when some complementary fractions of (x,y)
are pairs at d and e respectively. -/
structure Pairing (Pair : D → P → P → Prop) : Prop where
  test {d} : c.Good d → ∀ x y, c.Test d x y ↔
    ∃ (a b : P) (s t : ℝ≥0), Pair d a b ∧ s+t < 1 ∧ x = s • a ∧ y = t • b
  nn {d x y} : c.Good d → Pair d x y → 0 ≤ x ∧ 0 ≤ y
  trivial {d} : c.Good d → Pair d 0 0
  at_zero {x y} : Pair 0 x y → x = 0 ∨ y = 0
  scale {d x y} : c.Good d → Pair d x y → ∀ a : ℝ≥0, Pair (a • d) (a • x) (a • y)
  add {d e x y} {s t : ℝ≥0} :
    c.Good d → c.Good e → 0 ≤ x → 0 ≤ y →
    Pair d (s • x) (s • y) → Pair e (t • x) (t • y) →
    Pair (d+e) ((s+t) • x) ((s+t) • y)
  decompose {d e H} :
    c.Good d → c.Good e → PairFusion c.width H →
    (∀ x y, 0 ≤ x → 0 ≤ y → ∀ s t : ℝ≥0, s + t = 1 →
      Pair d (s • x) (s • y) → Pair e (t • x) (t • y) → H x y) →
    ∀ x y, Pair (d+e) x y → H x y

/-- A triangular catalog. -/
structure Triangular : Prop where
  zero : c.Good 0
  add {d e} : c.Good d → c.Good e → c.Good (d+e)
  scale {d} : c.Good d → ∀ s : ℝ≥0, c.Good (s • d)
  rate {d μ ν E r} (s : ℝ≥0) (hs : 0 < s) :
    c.Good d → c.Rate d μ ν E r →
    c.Rate (s • d) (s * μ) (s * ν) ((s:ℝ)^2 * E) (s * r)
  guard {A B C r} (s : ℝ≥0) (hs : 0 < s) :
    c.Good A.1 → c.Good B.1 → c.Good C.1 → c.Guard A B C r →
    c.Guard (s • A) (s • B) (s • C) (s * r)
  pairs : ∃ Pair, c.Pairing Pair

end OAI.NumberTheory.Langlands.BlochKato.TP.Catalog

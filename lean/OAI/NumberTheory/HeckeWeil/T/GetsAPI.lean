module
public import OAI.NumberTheory.HeckeWeil.T.Compare

/-!
# API: comparisons
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open scoped Classical

namespace Gen

/-- Calculus for `Gets` (g handleable if we have h), under confinement to
a finite cloud region. In particular, `Step` comparisons by literal
maps translate to this calculus (pay for number of summands). -/
class GetsRules : Prop where
  refl {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g : Gen K R} (hg : g.In s) : Gets C r s 0 g g
  mono {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c d : ℝ} (p : Gets C r s c g h) (le : c ≤ d) :
    Gets C r s d g h
  weaken {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h) {t} (hst : s ⊆ t) :
    Gets C r t c g h
  trans {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h i : Gen K R} {c d} (p : Gets C r s c g h) (q : Gets C r s d h i) :
    Gets C r s (c + d) g i
  shift {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h) (a b : ℝ) :
    Gets C r s (c + a - b) (g.shift a) (h.shift b)
  prod {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h)
      {D : Type} [Finite D] {g' h' : Gen K D} {d} (q : Gets C r s d g' h') :
    Gets C r s (c + d) (g.prod g') (h.prod h')
  rows {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h) {D : Type} [Finite D] (f : D → R) :
    Gets C r s c (g.rows f) (h.rows f)
  left {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h)
      {D : Type} [Fintype R] [Finite D] (A : Matrix D R K) :
    Gets C r s c (g.left A) (h.left A)

  /-- General partial bijection, for reindexing, zero-padding, scalar multiples,
  score changes, projections, iso, ... . Simpler variants below. -/
  piece {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} (hg : g.In s) (hh : h.In s)
      {Z : Type} (x : Z → g.X) (y : Z → h.X) (a : K) {c}
      (rel : ∀ t i j, g.view.rel t (x i) (x j) ↔ h.view.rel t (y i) (y j))
      (cost : ∀ i, C.scalar a + ↑(g.s (x i)) ≤ ↑(h.s (y i) + c))
      (get : ∀ r i, g.T r (x i) = a * h.T r (y i))
      (cover : ∀ r i, g.T r i ≠ 0 → i ∈ Set.range x)
      (box : ∀ r j, h.T r j ≠ 0 → (∀ t, ∃ z, h.view.rel t j (y z)) → j ∈ Set.range y) :
    Gets C r s c g h
  iso {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} (hg : g.In s) {e} (he : Iso g h e) :
    Gets C r s 0 g h
  restrict {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g : Gen K R} (hg : g.In s) {Z : Type} [Finite Z] (f : Z ↪ g.X)
      (hf : Box g.view (Set.range f)) :
    Gets C r s 0 (g.restrict f) g
  scale {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g : Gen K R} (hg : g.In s) (a : K) {c : ℝ} (hc : C.scalar a ≤ ↑c) :
    Gets C r s c (g.set (a • g.T)) g
  zero {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} (hg : g.In s) (hh : h.In s) (he : g.T = 0) (c) :
    Gets C r s c g h
  rescore {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g : Gen K R} (hg : g.In s) {t} (ht : g.view.Score t)
      {c : ℝ} (hc : ∀ i x, g.T i x ≠ 0 → t x ≤ g.s x + c) :
    Gets C r s c (g.rescore t ht) g

  /-- Project to a face of column support. -/
  face {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g : Gen K R} (hg : g.In s) {w} (hw : g.view.Score w)
      (hn : ∀ i x, g.T i x ≠ 0 → 0 ≤ w x)
      {U : Matrix R g.X K} (ht : ∀ i x, U i x = if w x = 0 then g.T i x else 0) :
    Gets C r s 0 (g.set U) g

  of_step {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} (hg : g.In s) (hh : h.In s)
      {k : ℕ} {c : ℝ} (p : Step C k c g h) :
    Gets C r s (c + C.unit r s * Real.log k) g h

  /-- Tagged sum, with full tags on both ends. -/
  concat {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {I : Type} [Finite I] {g h : I → Gen K R} {c}
      (p : ∀ i, Gets C r s c (g i) (h i)) :
    Gets C r s c (concat s g) (concat s h)
  fork {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {I : Type} [Finite I] {g : I → Gen K R} {h : Gen K R} (hh : h.In s) {c}
      (p : ∀ i, Gets C r s c (g i) h) {t} (ht : t ⊆ s) :
    Gets C r s (c + 2 * C.unit r s * Real.log (Nat.card I)) (Gen.concat t g) h
  of_branch {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {I : Type} [Finite I] {g : I → Gen K R}
      (p : ∀ i, (g i).In s) (i : I) {t} (ht : t ⊆ s) :
    Gets C r s 0 (g i) (Gen.concat t g)

  /-- Add across a finite index. -/
  of_sum {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} (hg : g.In s) (hh : h.In s)
      {I : Type} [Fintype I] (T : I → Matrix R g.X K) (he : g.T = ∑ i, T i)
      {c} (p : ∀ i, Gets C r s c (g.set (T i)) h) :
    Gets C r s (c + 2 * C.unit r s * Real.log (Nat.card I)) g h

  /-- Consequence on raw hub price. -/
  hub {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h) (P : Price Site C) (J : ℝ) :
    P.hubPrice r g J ≤ P.hubPrice r h J + ↑c
  full {K : Type} [Field K] {C : Tariff K} [C.Full] {r : ℝ}
      {s : Finset Plane} {R : Type} [Finite R]
      {g h : Gen K R} {c} (p : Gets C r s c g h) (hg : g.Full)
      (hne : Nonempty (Price Site C)) :
    h.Full

namespace Gets
export GetsRules (refl mono weaken trans shift prod rows left piece iso restrict scale zero
  rescore face of_step concat fork of_branch of_sum hub full)
end Gets

end Gen

/-- Comparison interface. -/
class GetsAPI : Prop where
  getsRules : Gen.GetsRules

attribute [instance] GetsAPI.getsRules

end OAI.NumberTheory.HeckeWeil.T

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Arena
public import Mathlib.Algebra.MonoidAlgebra.Module

/-!
Pressure/contact seam for P9 TP spectral extension (Synthetic I §48).

`Tap.NoArbitrage μ A`: transactions in operator-valued tap scenes cannot
reach upgraded seed marks with insufficient spending. Finitary. Deduced
elsewhere from scalar pressure, compatible prices of operator-valued arrays,
and comparison with independent increments. Here `μ` is the Euclidean
spectral intensity underlying Bose pressure.

Taps are (signal f formal polynomial, site selector s, level h). Two kinds:
* `s = mark c`: site `(1-cη)e`, bonus `η*h`.
* `s = edge k`: facet tap at `e+√η*k`, bonus `√η*h`.

Thus a facet with normal d and bound b is `edge (d.key page)` with level `-b`.
The facet constraint becomes active at momentum violating the bound.
The row price a>0 ensures marks can be compared, and the upgrades paid,
on intersections of these strict half spaces and r>a.

All transactions only *add* taps. Always finite scene, with signals commuting,
zero constant term.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap

open MeasureTheory NNReal

abbrev Signal (A Row : Type) [Ring A] :=
  AddMonoidAlgebra A (Row →₀ ℕ)

inductive Spot (ι : Type)
  | mark (c : ℝ≥0)
  | edge (k : Key ι)

abbrev Entry (ι A Row : Type) [Ring A] := Signal A Row × Spot ι × ℝ

abbrev Scene (ι A Row : Type) [Ring A] := Set (Entry ι A Row)

variable {ι A Row : Type} [Ring A]

def X (i : Row) : Signal A Row := AddMonoidAlgebra.single (Finsupp.single i 1) 1

def Fresh (S : Scene ι A Row) (i : Row) : Prop :=
  ∀ t ∈ S, ∀ m ∈ t.1.coeff.support, m i = 0

structure Legal (S : Scene ι A Row) : Prop where
  positive : ∀ t ∈ S, t.1.coeff 0 = 0
  commute : ∀ t ∈ S, ∀ u ∈ S, Commute t.1 u.1

structure Bundle (ι : Type) where
  plot : Plot ι
  base : ℝ
  c : ℝ≥0
  h : ℝ

def Bundle.taps (B : Bundle ι) (f : Signal A Row) : Scene ι A Row :=
  insert (f, .mark 0, B.base)
    (insert (f, .mark B.c, B.h)
      {t | ∃ d b, (d, b) ∈ B.plot.tests ∧
        t = (f, .edge (d.key B.plot.page), -b)})

def Bundle.split (B : Bundle ι) (f : Signal A Row) (i : Row) (d : Dir ι) (b : ℝ) :
    Scene ι A Row :=
  insert (X i, .edge (d.key B.plot.page), -b)
    (insert (f - X i, .edge ((-d).key B.plot.page), b)
      (B.taps (X i) ∪ B.taps (f - X i)))

variable [Algebra ℚ A]

/-- One free local deduction with indicated set of premises. -/
inductive Free (a : ℝ) : Scene ι A Row → Entry ι A Row → Prop
  | zero (s h) : Free a ∅ (0, s, h)
  | weaken (f s) {h k : ℝ} (le : k ≤ h) : Free a {(f, s, h)} (f, s, k)
  | smul (q : ℚ) (f s h) : Free a {(f, s, h)} (q • f, s, h)
  | add (f g s h) : Free a {(f, s, h), (g, s, h)} (f + g, s, h)
  | mul (f g s h k) : Free a {(f, s, h), (g, s, k)} (f * g, s, h + k)
  | root (f c) {n : ℕ} {h k : ℝ} (hn : 0 < n) (le : h ≤ k) :
      Free a {(f, .mark c, h), (f^n, .mark c, n * k)} (f, .mark c, k)
  | mark (f) (B : Bundle ι) (c : ℝ≥0) (h : ℝ)
      (le : ∀ ξ ∈ B.plot.region a, h - c * rad ξ ≤ B.h - B.c * rad ξ) :
      Free a (B.taps f) (f, .mark c, h)

/-- One step from S adding taps; real field is cost. -/
inductive Step (μ : Measure (Mom ι)) (a : ℝ) (S : Scene ι A Row) :
    Scene ι A Row → ℝ → Prop
  | free {P t} (old : P ⊆ S) (ded : Free a P t) :
      Step μ a S (insert t S) 0
  /-- Append at e a right linear combination of available central signals.
  Each term has central signal but arbitrary operator coefficient on right. -/
  | operator (σ : Type) [Fintype σ] (f : σ → Signal A Row) (r : σ → A)
      (cent : ∀ j g, Commute (f j) g) (h : ℝ)
      (old : ∀ j, (f j, .mark 0, h) ∈ S) :
      Step μ a S (insert
        ((∑ j, f j * AddMonoidAlgebra.single 0 (r j)), .mark 0, h) S) 0
  | pay (B : Bundle ι) (c : B.c = 2) (h : ℝ) (le : B.h ≤ h)
      (cap : B.plot.capped a) (f) (old : B.taps f ⊆ S) :
      Step μ a S (insert (f, .mark 1, h) S) (B.plot.fee μ a (h - B.h))
  | split (B : Bundle ι) (f) (old : B.taps f ⊆ S) (i : Row) (fresh : Fresh S i)
      (d : Dir ι) (b : ℝ) :
      Step μ a S (S ∪ B.split f i d b) 0

/-- Legal finite run adding taps, paying costs. -/
inductive Run (μ : Measure (Mom ι)) (a : ℝ) (start : Scene ι A Row) :
    Scene ι A Row → ℝ → Prop
  | init (fin : start.Finite) (legal : Legal start) : Run μ a start start 0
  | next {S T cost delta} (old : Run μ a start S cost) (step : Step μ a S T delta)
      (fin : T.Finite) (legal : Legal T) : Run μ a start T (cost + delta)

def start {σ : Type} (plots : σ → Plot ι) (base : σ → ℝ) (row : σ → Row) :
    Scene ι A Row :=
  ⋃ i, Bundle.taps ⟨plots i, base i, 2, 0⟩ (X (row i))

/-- Final pressure interface, for a given operator algebra and momentum measure. -/
def NoArbitrage (μ : Measure (Mom ι)) (A : Type) [Ring A] [Algebra ℚ A] : Prop :=
  ∀ (a : ℝ), 0 < a →
  ∀ (σ : Type) [Fintype σ] (plots : σ → Plot ι) (base : σ → ℝ),
    (∀ i, (plots i).capped a) →
    (∀ i, ∀ ξ ∈ (plots i).region a, base i ≤ -(2 * rad ξ)) →
  ∀ (Row : Type) (row : σ → Row), Function.Injective row →
  ∀ (c : ℝ≥0), c ≤ 2 →
  ∀ (S : Scene ι A Row) (cost : ℝ),
    Run μ a (start plots base row) S cost →
    (∀ i, (X (row i), .mark c, 0) ∈ S) →
    (2 - (c : ℝ)) * (∑ i, (plots i).mass μ a) ≤ cost

end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Tap

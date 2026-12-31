module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Layout
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI

/-!
# Common coefficients for simultaneously realizing sensor tests

Paper 1 P:common, P:pen. One sensor group, one local
placement (no averaging here). Realize a profile test on a truncated band
by a family of layouts.

* `Config.target` is the probe to realize: records, physical tests of
  the truncated profiles, and an arbitrary letter score ticket at 0.
* `Config.raw` is the supremum over layout readings, still needing
  normalization (subtract `Config.fee`). All coefficients come from
  `Tape`, **independent of placement or weights**.
* Iterate small step `step m` then large base span index `n`.
* The approximation compares probes in both directions. Penalty version
  for the lower bound, under a reserve condition, at additional scalar
  penalty cost.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Filter Literal
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {I J W L N : Type}

/-- Local strict gauge margin at given intercepts. -/
def Tape.Margin [Fintype I] (t : Tape I L (QpBar p)) (h : I → ℝ) : Prop :=
  ∀ i (z : I →₀ ℕ), z ≠ Finsupp.single i (t.degree i) →
    ‖(t.gauge i).coeff z‖ < Real.exp ((∑ j, z j * h j) - t.degree i * h i)

/-- Local admissibility of a tape. -/
structure Tape.Valid [Fintype I] (t : Tape I L (QpBar p)) (h : I → ℝ) : Prop where
  letter : ∀ i l, ‖t.y i l‖ ≤ 1
  monic : ∀ i, (t.gauge i).coeff (Finsupp.single i (t.degree i)) = 1
  weight : ∀ i, ∀ z ∈ (t.gauge i).support, z ≠ Finsupp.single i (t.degree i) →
    t.degree i * h i < ∑ j, z j * h j
  pos : ∀ i, 0 < t.degree i
  margin : t.Margin h

/-- Special and pad request step. -/
def step (m : ℕ) : ℚ≥0 := (m.factorial : ℚ≥0)⁻¹

namespace Config

variable (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N) (c : LocalScene p N)

/-- Room for reserve requests with intercepts v at center and u at records. -/
structure Reserve [Fintype I] (v u : I → ℝ) : Prop where
  head_lt : ∀ i, r.h i < v i
  lt : ∀ i, u i < v i
  lt_pad : ∀ i s j, v i < r.d i s j
  margin : t.Margin v

open Bose in
/-- Scalar penalty cost premise. -/
def Loss [Fintype W] (v u : I → ℝ) (m : ℕ) (φ : I → ℕ → ℝ) (B : I → ℝ) : Prop :=
  ∀ i,
    let b := ((step m : ℝ) * (t.degree i : ℝ))⁻¹
    let F := Scalar.model c.ordinary a.site b (0, v i)
      (fun w => (r.w w, u i)) (r.point, r.h i)
    (⨆ k, F 0 k k) ≤ (⨆ k, F (φ i) k k) + ↑(B i)

variable [Finite L]

/-- Probe to realize. -/
def target [VerticalSystem] [Nontrivial N] (ticket : L → ℝ) : Probe c.D.data L :=
  (PF.sense c a t.y r.w r.trunc).val * c.D.score (0,0) id ticket

variable [Fintype I] [Fintype J] [Fintype W]


/-- Capped layout reading. -/
def cap (m n : ℕ) (ticket : L → ℝ) (φ : I → ℕ → ℝ)
    (d : Layout I J W) : Probe c.D.data L :=
  let P := r.price t.degree n ticket φ
  c.reader.read (d.input c.frame P (-(r.span n))) (d.output c.frame P (r.span n))
    (d.tag (step m) P (fun x => a.site (r.sites x)))
    (d.matrix c.frame (step m) t)

/-- Raw realization. -/
def raw (m n : ℕ) (ticket : L → ℝ) (φ : I → ℕ → ℝ) : Probe c.D.data L :=
  ⨆ d, r.cap t a c m n ticket φ d

/-- Local guarantee. -/
structure Guarantee [VerticalSystem] [Nontrivial N]
    (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N) : Prop where
  approx (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ (c : LocalScene p N) (ticket : L → ℝ),
        r.raw t a c m n ticket 0 ≤
          (r.target t a c ticket).shift ↑(r.fee c.frame.m n + ε) ∧
        r.target t a c ticket ≤
          (r.raw t a c m n ticket 0).shift ↑(-r.fee c.frame.m n + ε)

  penalty {v u} (hr : r.Reserve t v u) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop,
      ∀ (c : LocalScene p N) (ticket : L → ℝ)
        (φ : I → ℕ → ℝ) (_ : ∀ i, Monotone (φ i))
        (B : I → ℝ) (_ : r.Loss t a c v u m φ B),
        r.target t a c ticket ≤
          (r.raw t a c m n ticket φ).shift ↑(-r.fee c.frame.m n + ε + ∑ i, B i)

end Config

/-- Common coefficients guarantee for the chosen vertical system. -/
class API [VerticalSystem] : Prop where
  guarantee {p : ℕ} [Fact p.Prime] {I J W L N : Type} [Nontrivial N]
      [Fintype I] [Fintype J] [Nonempty J] [Fintype W] [Finite L]
      {r : Config I J W} {t : Tape I L (QpBar p)}
      (hr : r.Valid) (ht : t.Valid r.h) (a : Apt N) : r.Guarantee t a

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Voucher
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.EnvelopeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Duel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.World
public import OAI.Probability.Langlands.Capped
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Pricing kernel theorem API

Paper 1 'Directed tensor prices'. Arithmetic-independent pricing theorem,
used to build generic and local prices from arithmetic deck constructions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Probability.Langlands

open scoped Ac NNReal
open Pricing Classical

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]

/-- Properties accompanying each issued price p. p is the *unscored* version;
`p.score` is the resulting scored price. -/
structure Issued (R : Ledger I H) (t : Timer I) (g : Gap H) (k : Kit C)
    (b : Deck I C H) (p : Price C H) : Prop where
  cert : R.cert k b p
  raw : p.Raw k.good
  scoreLaw : p.ScoreLaw k.good
  cheap : ∀ q : ℚ, q ≠ 0 → p.score.scalar (q • aid (tUnit C)) = 0
  /-- Calibration of two-event prices on the original vertical law. -/
  pair {X Y : C} (hX : k.good X) (hY : k.good Y) {s u : ℝ} (h : s ≤ u)
      (c d : ℝ≥0) (f : Mor X Y) :
    p.score.cost (.leaf X s c) (.leaf Y u d) f =
      thermal (b.obs.base.law (.leaf X c) (.leaf Y d) f) (u-s)
  /-- Isometry on any Euclidean cone. -/
  cone_width {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {S : Set E} {put : E → H} (cone : Eucone g.d S put)
      {x y} (hx : x ∈ S) (hy : y ∈ S) (u v : ℝ) :
    p.score.width {(put x,u),(put y,v)} = √(‖x-y‖ ^ 2 + (u-v) ^ 2)
  /-- Strong star curvature forces unit rays opposed. -/
  opposed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {S : Set E} {put : E → H} (cone : Eucone g.d S put)
      {x y} (hx : x ∈ S) (hy : y ∈ S) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
      (star : b.Star t (put x) (put y)) :
    x+y = 0

/-- Pricing kernel theorem. -/
class KernelAPI : Prop where
  issue {I H : Type} [Zero H] (t : Timer I) (g : Gap H) :
    ∃ R : Ledger I H, R.Certified t ∧
      ∀ {C : Ac.{0}} [Tensor C] [QLinear C] {k : Kit C} {b : Deck I C H},
        b.Law t k → b.WireLaw t k g.d → HasDuels t k b.obs →
        ∃ p, Issued R t g k b p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

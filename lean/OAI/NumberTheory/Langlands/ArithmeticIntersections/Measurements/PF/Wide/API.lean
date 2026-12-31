module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Array
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar

/-!
# Sensor comparison: theorem interface

Paper 1, measurements:P:thm (Sensor comparison), in the directed-price model
of our formalization.

* Background tensors are plays (using tags, including to encode split
  port shifts), with integral supporting data.
* The background restriction condition actually used is a generic
  inequality **of probes**: after any further tensoring over labels.
  See `Restrict` for obtaining this via generic restriction
  gates and the generic price's singular number bounds.
* For the measured configuration we give a coupon ("settlement"):
  nonempty set of measuring primes, common tensor in potentially different
  ports, layout, outside budgets and payment by score slack. This is where
  the outside-budget fee enters. E.g. giving up `c / #E` score on each tag
  in the coupon as compared to average measured scores lets one pay `c`
  outside. When the comparison at those average scores has restriction
  fee `C`, the fee `e` charged below is then `#E * C + c`.
* Number fields: finite Galois (can take Galois closure); archimedean
  sums are means over embeddings.
* Expected prices use upper means (allowing arbitrary positive mean
  extension) so no measurability lemma for the local sensor price
  is required.

Neither this file nor its imports should need sensor comparison for
their statement or definitions. `SensorTheorem` includes the main arithmetic
and price conclusions. Joint convexity under motions and vertical translation
also holding for each local sample, and tariff-to-charge lemmas, are provided
separately.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Arith
open scoped PrimeCentral

variable [VerticalSystem] {B : Base} {N : Type} [Nontrivial N]
    [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] {X : Roster B N}

namespace Batch

variable {L : Type} [Finite L] (b : Batch N L) (S : Station X) (x : Play B N L)

/-- Supporting pack. -/
abbrev here := b.support S.samples (S.render x) 0

/-- Generic price here. -/
abbrev P := S.samples.price (b.here S x)

/-- Subgradient here. -/
abbrev Sub := b.Subgrad S.samples (S.render x)

/-- Price function properties and comparison. -/
structure Comparison : Prop where
  price_lt : b.P S x < ⊤
  homogeneous {t : ℝ} : 0 < t →
    S.samples.price (b.grow S.samples (S.play x) t) = (t : EReal) * b.P S x
  losses : ∃ c : ℝ, ∀ E : Finset Nat.Primes,
    E.card * b.P S x ≤ (∑ p ∈ E, S.samples.av p (b.here S x)) + c

  exists_sub : b.P S x ≠ ⊥ → ∃ d, b.Sub S x d
  global_support : b.P S x ≠ ⊥ → ∀ d, b.Sub S x d →
    ∀ z, b.P S x + b.pair d z ≤ b.price S.samples (S.render x) z
  weight : b.P S x ≠ ⊥ → ∀ d, b.Sub S x d →
    ∀ g, (b.r g).Weights (d g)

  pf {E} (h : Finset.Nonempty E) (d : b.Param)
      (y : Settlement X (.standard h) L) (v : b.Moves) (e : ℝ) (fee : b.G → ℝ) :
    b.P S x ≠ ⊥ → b.Sub S x d →
    X.generic.ofTrial (x.paint 0) ≤ y.voucher.shift (e / E.card : ℝ) →
    b.Balanced E v → b.Pays E v d fee →
    E.card * b.P S x ≤
      (∑ p ∈ E, S.samples.av p (b.measure S.samples (y.payment S) v)) +
      ((e + ∑ g, fee g : ℝ) : EReal)

end Batch

structure Results (S : Station X) : Prop where
  bare {L} [Finite L] (x : Play B N L) :
    x.Integral → S.samples.price (S.render x) = (X.generic.ofTrial (x.paint 0)).price
  comparison {L} [Finite L] (b : Batch N L) (x : Play B N L) :
    b.Valid → x.Integral → b.Comparison S x

class SensorTheorem [VerticalSystem] : Prop where
  results {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    [B.Regular] [Full B.R] {N : Type} [Nontrivial N]
    {X : Roster B N} (S : Station X) : Results S

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

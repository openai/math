module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Power
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Raw
public import OAI.NumberTheory.Langlands.Tensor.Format.Hist

/-!
# Scored envelope API

Paper 1 §Regrouping and direct sums, Extending the scores.

`[EnvelopeAPI]` says the scored envelope of an unscored raw price satisfies
all the price laws. It is characterized by powered histogram sectors, even
using sites before some have merged; this also serves to lift rules such
as placement convexity and arithmetic comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac
open Tensor (Format)

namespace Price

variable {C : Ac.{0}} [Tensor C] {H : Type}

/-- Lower bounds witnessed by a local box in a power. -/
def boxRates (p : Price C H) (A B : Ports C) {L : Type} [Finite L]
    (F : Format (H × ℝ) L) (σ : L → ℝ) (f : L → Mor A.obj B.obj) : Set (WithBot ℝ) :=
  {b | ∃ (s : Shape) (_ : Nonempty s.pos) (P : Set (s.pos → L)) (t : ℝ),
    (Format.pi (fun _ : s.pos => F)).IsBox P ∧
    (∀ j ∈ P, powEntries A B s f j ≠ 0 → t ≤ ∑ᶠ i, σ (j i)) ∧
    ↑(Nat.card s.pos) * b ≤
      p.val (A.pow s) (B.pow s) (.pi fun _ => F) 0 (P.indicator (powEntries A B s f)) + ↑t}

/-- Scored envelope. -/
def score (p : Price C H) : Price C H where
  val A B _ _ F σ f := sSup (p.boxRates A B F σ f)
  width := p.width

variable [Zero H]

structure ScoreLaw (p : Price C H) (good : C → Prop) : Prop where
  law : p.score.Law good
  unscored : ∀ {A B} {L : Type} [Finite L] {F : Format (H × ℝ) L} {f},
    Allowed good A B F 0 f → p.score.val A B F 0 f = p.val A B F 0 f
  sector : ∀ {A B} {S L : Type} [Finite L] (φ : S → H × ℝ) {F : Format S L} {σ f},
    Allowed good A B F σ f → ∀ c,
    (p.score.val A B (F.map φ) σ f ≤ c ↔
      ∀ (s : Shape) [Nonempty s.pos] (j : s.pos → L),
        p.val (A.pow s) (B.pow s) (.pi fun _ => F.map φ) 0
            ((F.sector j).indicator (powEntries A B s f))
          + ↑(∑ᶠ i, σ (j i)) ≤ ↑(Nat.card s.pos) * c)

end Price

/-- Envelope theorem. Closure in `EnvelopeClosure`: theorem `envelopeAPI`. -/
class EnvelopeAPI : Prop where
  score : ∀ {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {p : Price C H} {good},
    p.Raw good → p.ScoreLaw good

theorem Price.Raw.score [EnvelopeAPI]
    {C : Ac.{0}} [Tensor C] {H : Type} [Zero H] {p : Price C H} {good}
    (hp : p.Raw good) : p.ScoreLaw good :=
  EnvelopeAPI.score hp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

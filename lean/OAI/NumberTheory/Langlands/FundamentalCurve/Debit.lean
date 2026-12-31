module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Frame
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.DefectBound

/-!
# Quantitative defect test

Suppose a diagonal matrix of rational operators differs from a
strict matrix (at one point) by a rank-matrix product through size m.
Then total strictness defect (the sum of normalized defects on the diagonal)
is at most m.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]

namespace Scores

variable {W : Type} {P : Pool W}

structure Debit (d : Model k P) (s : Scores A d.R) (δ : A.Pt → d.R → ℝ) : Prop where
  nonneg (p) {x} : s.rat x → 0 ≤ δ p x
  continuous {x} : s.rat x → Continuous (fun p => δ p x)
  strict {p x} : s.rat x → (s.StrictAt p x ↔ δ p x = 0)
  move (σ p) {x} : s.rat x → δ p (d.move σ x) = δ p x
  bound {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p) (x : ι → d.R) (a : ι → Fin m → d.R) (b : Fin m → ι → d.R)
    (rat : ∀ i, s.rat (x i))
    (h : ∀ i j, s.StrictAt p ((if i = j then x i else 0) - ∑ k, a i k * b k j)) :
    ∑ i, δ p (x i) ≤ m

def HasDebit (d : Model k P) (s : Scores A d.R) : Prop := ∃ δ, Debit d s δ

end Scores

namespace Wires

variable (W : Wires A k)

/-- Unnormalized defect on wire endomorphisms, additive under binary
direct sums, Lipschitz-at-zero relative to strict maps. -/
structure Debit (δ : {X : W.C} → A.Pt → Mor X X → ℝ) : Prop where
  nonneg (p) {X} {x : Mor X X} : W.score.rat x → 0 ≤ δ p x
  continuous {X} {x : Mor X X} : W.score.rat x → Continuous (fun p => δ p x)
  strict {p X} {x : Mor X X} : W.score.rat x → (W.score.StrictAt p x ↔ δ p x = 0)
  close {p X} {x y : Mor X X} :
    W.score.StrictAt p y → W.score.rat x → δ p x ≤ W.score.rank (x-y)
  bip (p) {X Y} {x : Mor X X} {y : Mor Y Y} :
    W.score.rat x → W.score.rat y → δ p (bip.map x y) = δ p x + δ p y
  iso (p) {X Y} (e : IsoA X Y) {x} :
    W.score.Clear e.hom → W.score.rat x →
    δ p (e.inv ≫ₐ x ≫ₐ e.hom) = δ p x
  wr (p) {X} {x : Mor X X} : W.score.rat x →
    ∀ Y, δ p (x ▷ₐ Y) = δ p x * W.size Y

def HasDebit : Prop := ∃ δ, W.Debit δ

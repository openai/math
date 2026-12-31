module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import OAI.NumberTheory.Langlands.Tensor.Tariff

/-!
# The raw-volume rules

Also valid for averages of different prices under a fixed tariff.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

/-- Real assignment to arrays, with intended meaning only on sound ones. -/
structure Raw (F : Type) where
  val : ∀ {R B C} [Fintype R] [Fintype B] [Fintype C], Tri F R B C → ℝ

variable {F : Type} [Field F]

open scoped Classical in
/-- Rules of raw volume. All affine. -/
structure Raw.Law (u : Raw F) (τ : Tariff F) : Prop where
  reindex :
    ∀ {R B C R' B' C'} [Fintype R] [Fintype B] [Fintype C]
      [Fintype R'] [Fintype B'] [Fintype C'] {X : Tri F R B C}, X.Sound →
    ∀ (r : R ≃ R') (b : B ≃ B') (c : C ≃ C'),
      u.val (X.reindex r b c) = u.val X
  shift :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    ∀ d, u.val (X.shift d) = u.val X + d
  row_le :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    ∀ (M : Matrix R R F), (X.row M).Sound →
    ∀ d : ℝ, (∀ i j, τ.charge (M i j) ≤ ↑d) →
      u.val (X.row M) ≤ u.val X + d
  col_le :
    ∀ {R B C C'} [Fintype R] [Fintype B] [Fintype C] [Fintype C']
      {X : Tri F R B C} {Y : Tri F R B C'}, X.Sound → Y.Sound →
    ∀ M : Matrix C C' F, Y.mat = X.mat * M →
    ∀ d : ℝ, (∀ i j, τ.charge (M i j) + ↑(Y.score j) ≤ ↑(X.score i) + ↑d) →
      u.val Y ≤ u.val X + d
  face_le :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X Y : Tri F R B C},
      X.Sound → Y.Sound →
    ∀ (r : R → ℝ) (c : C → ℝ),
      (∀ i j k, X.mat (i,j) k ≠ 0 → 0 ≤ r i + c k) →
      (∀ i j k, Y.mat (i,j) k = if r i + c k = 0 then X.mat (i,j) k else 0) →
      Y.score = X.score →
      u.val Y ≤ u.val X
  base :
    ∀ (R B) [Fintype R] [Fintype B] [Nonempty R] [Nonempty B],
      u.val (.base F R B) = Real.log (Fintype.card B)
  prod :
    ∀ {R B C R' B' C'} [Fintype R] [Fintype B] [Fintype C]
      [Fintype R'] [Fintype B'] [Fintype C']
      {X : Tri F R B C} {Y : Tri F R' B' C'}, X.Sound → Y.Sound →
      u.val (X.prod Y) = u.val X + u.val Y
  pow :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C]
      {X : Tri F R B C}, X.Sound →
    ∀ I [Fintype I] [DecidableEq I],
      u.val (X.pow I) = Fintype.card I * u.val X
  reps :
    ∀ {R B C} [Fintype R] [Fintype B] [Fintype C] {X : Tri F R B C}, X.Sound →
    ∀ S [Fintype S] [Nonempty S], u.val (X.reps S) = u.val X
  copies :
    ∀ {R B C B' S} [Fintype R] [Fintype B] [Fintype C]
      [Fintype B'] [Fintype S] [Nonempty S]
      {X : Tri F R B C}, X.Sound →
    ∀ e : S → B ≃ B', u.val X ≤ u.val (X.copies e)
  pair :
    ∀ {R B C R' C'} [Fintype R] [Fintype B] [Fintype C]
      [Fintype R'] [Fintype C']
      {X : Tri F R B C} {Y : Tri F R' B C'}, X.Sound → Y.Sound →
      let p : ℝ := Fintype.card R / ((Fintype.card R : ℝ) + Fintype.card R')
      u.val (X.pair Y) - (p * u.val X + (1-p) * u.val Y) ∈
      Set.Icc (-Real.log 2) (Real.binEntropy p)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

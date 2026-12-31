module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene

/-!
`FixedScene` is `LocalScene` with the frame (and scale) specified.
We repeat the fields here rather than refactoring `LocalScene` to avoid
disruption and more nested projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC
open scoped Ac

open Classical in
structure FixedScene {s : Scale} (frame : Oscillator.Frame s) (p : ℕ) [Fact p.Prime] (N : Type) where
  /-- Model for prices. -/
  C : Ac.{0}
  [tensor : Tensor C]
  [qLinear : QLinear C]
  good : C → Prop
  D : Scene C (RayStar N) good
  bookLaw : D.toPrice.BookLaw good
  cheap : ∀ q : ℚ, q ≠ 0 → D.scalar (q • aid (tUnit C)) = 0
  reader : Literal.Reader s (QpBar p) N D.data
  readerLaw : reader.Law (localBudget frame p)
  blends : reader.Blends D (localBudget frame p)
  read_tag {L : Type} [Finite L] (T : Literal.Tag N) (u : L → T.Val) :
    reader.read .one .one T (fun l i _ _ _ => if u l = i then 1 else 0) =
    D.tag T.fmt T.score u
  read_vertical {L : Type} [Finite L] {A B T} (t : ℝ) {f : Literal.Entries (QpBar p) L A B T}
    (h : Literal.Valid (localBudget frame p) A B T f)
    (h' : Literal.Valid (localBudget frame p) (A.vertical t) (B.vertical t)
      (T.map (higher t)) f) :
    reader.read (A.vertical t) (B.vertical t) (T.map (higher t)) f =
    D.vert t (reader.read A B T f)

attribute [instance] FixedScene.tensor FixedScene.qLinear

variable {s : Scale} {f : Oscillator.Frame s} {p : ℕ} [Fact p.Prime] {N : Type}

abbrev FixedScene.toLocalScene (x : FixedScene f p N) : LocalScene p N :=
  { x with s, frame := f }

abbrev LocalScene.toFixedScene (x : LocalScene p N) : FixedScene x.frame p N :=
  { x with }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Price.BookLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalBudget
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Law
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Bridge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Frame
public import OAI.NumberTheory.Langlands.AbelRat

/-!
# Local scenes

These are the samples used in the vertical spectrum construction. They combine
a book scene with an interpretation of literal matrices at the prime.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC
open scoped Ac

/-- Translate all bundle times uniformly. -/
abbrev Literal.Bundle.vertical {s : Scale} (A : Literal.Bundle s) (t : ℝ) :=
  A.place (fun i => A.time i + t) A.scores

open Classical in
/-- A local sample, bundling directed prices and a compatible literal reader. -/
structure LocalScene (p : ℕ) [Fact p.Prime] (N : Type) where
  /-- Model for prices. -/
  C : Ac.{0}
  [tensor : Tensor C]
  [qLinear : QLinear C]
  good : C → Prop
  D : Scene C (RayStar N) good
  bookLaw : D.toPrice.BookLaw good
  cheap : ∀ q : ℚ, q ≠ 0 → D.scalar (q • aid (tUnit C)) = 0
  /-- Scale for the literal operations. -/
  s : Scale
  frame : Oscillator.Frame s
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

attribute [instance] LocalScene.tensor LocalScene.qLinear

namespace LocalScene

variable {p : ℕ} [Fact p.Prime] {N L : Type} (c : LocalScene p N)

/-- Shorthand for the literal budget of this sample. -/
abbrev budget : Literal.Budget c.s (QpBar p) := localBudget c.frame p

@[simp] theorem reader_ticket [Finite L] {I : Type} [Finite I] (x : Book N)
    (u : L → I) (w : I → ℝ) :
    c.reader.ticket x u w = c.D.score x u w :=
  c.read_tag (.single x w) u

@[simp] theorem reader_record [Finite L] {I : Type} [Finite I] (x : Book N) (u : L → I) :
    c.reader.record x u = (c.D.record x u).val :=
  c.reader_ticket x u 0

end LocalScene
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

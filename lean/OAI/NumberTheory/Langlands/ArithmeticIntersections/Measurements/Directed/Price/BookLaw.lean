module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Config
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Law
public import OAI.NumberTheory.Langlands.Tensor.WidthDefs

/-!
# Geometry of directed prices

Price rules when the sites form a book.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Tensor (Format meanWidth)

variable {C : Ac.{0}} [Tensor C] {N : Type}

open Classical in
structure Price.BookLaw (p : Price C (RayStar N)) (good : C → Prop) : Prop
    extends p.Law good where
  width_apt : ∀ (a : Apt N) (s : Finset Plane),
    p.width (s.image a.site) = meanWidth s
  width_pair : ∀ x y, p.width {x, y} = Book.distE x y

  -- joint convexity in scores (valid on the original format), positions and times
  joint : ∀ {A B : Ports C}, A.Good good → B.Good good →
    ∀ {S L ι : Type} [Finite L] [Finite ι] (F : Format S L) (a : S → Apt N)
      (f : L → Mor A.obj B.obj) (w : ι → ℝ) (x : ι → Config A.pos B.pos S L)
      (z : Config A.pos B.pos S L),
    (∀ i, 0 ≤ w i) → (∑ᶠ i, w i) = 1 → z = ∑ᶠ i, w i • x i →
    (∀ i, F.LocalSum (x i).score) →
    (∀ i, (x i).Runs A B f) → z.Runs A B f →
    p.placed A B F a f z ≤
      ∑ᶠ i, (↑(w i) : WithBot ℝ) * p.placed A B F a f (x i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

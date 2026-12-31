module

public import OAI.NumberTheory.Langlands.PanelRule
public import OAI.NumberTheory.Langlands.AR.Defs
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
# A Gaussian register

Unit generic length row with an equivariant Book, with Gaussian laws and
zero heights on all upper cuts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR

open MeasureTheory

variable {I : Type} {n : I → ℝ} {R : AR n}

structure Register (Ω : Type) (P : R.C) where
  unit : len _ (R.gen P) = 1
  book : Book Ω (Score2 (Sb (R.gen P)))
  law {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) :
    (book (p.point x)).law = p.gauss book.rate x
  d_zero z t : R.d P ((book z).ge t) = 0
  gate : Equiv.Perm Ω → IsoA P P
  gate_one : gate 1 = IsoA.refl _
  gate_mul e f : gate (e * f) = (gate e).trans (gate f)
  gate_book e z t : (R.gen.map (gate e).hom).push ((book z).ge t) =
    (book (z.comap e)).ge t

end OAI.NumberTheory.Langlands.AR

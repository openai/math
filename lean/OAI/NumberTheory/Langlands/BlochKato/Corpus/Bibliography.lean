module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Economy
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Angle

/-!
# Family accounting and optimizers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section S7 Sheets Transverse
open scoped NNReal

/-- Ascending-slope regularity test. -/
def Both {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (S : Desk L) :=
  ∀ X, S.φ.Regular X ↔ ∀ i : Bool, (S.val i).Regular X

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

structure Bibliography (R : Radar F) (c : Corners F) : Prop extends Economy R c where
  grid : Degree.GridAPI.{0}
  energy : Degree.EnergyAPI.{0}
  prox : Suite F
  whole (M : F.Model) (fin : M.FiniteChi) {a b : ℝ≥0} (p : 0 < a) (q : 0 < b) :
    Both (S7.whole M a b)
  cell (M : F.Model) (fin : M.FiniteChi) {a b : ℝ≥0} (p : 0 < a) (q : 0 < b)
    {x y} (h : F.Cell x y) :
    Both (window M a b h.le)
  nullity : F.NullityFacts
  unary (i) : F.UnaryLaws i
  peel (i) : F.Peel i

end OAI.NumberTheory.Langlands.BlochKato.Corpus

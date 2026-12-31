module

public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Border
public import OAI.NumberTheory.Langlands.BlochKato.Corpus.Bibliography
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Cornice

/-!
# Square Compendium on a viewer

Product statements are for external unit. So are the generation
statements. Family laws and accounting also apply to coefficient intervals
(with lengths rank-normalized afresh there).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Corpus

open Section S7 Sheets Transverse
open scoped NNReal

open Square ArithmeticIntersections.Packet

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable [Scene F] {S : Space} {ι : Type} {A : Slots G ι S}
variable (V : Viewer A F)

/-- `none`: all integral families. `some i`: the unary integral families. -/
def integral (F : Fam B.D) (k : Option Bool) : Set F :=
  {x | x ≤ F.scalar 0 ∧ ∀ i, k = some i → F.Straight i x}

/-- Closed in the sense of our purity criterion. -/
structure Spanning (k : Option Bool) (J : Set F) : Prop where
  slot (i) (keep : k = none ∨ k = some i) (X) : V.slot i X ∈ J
  ext (u) : F.scalar 0 ⊓ V.ext.inc u ∈ J
  joins : ∀ K ⊆ J, sSup K ∈ J
  meets : ∀ K ⊆ J, K.Nonempty → sInf K ∈ J

def PureBasis : Prop :=
  ∀ k, IsLeast {J | Spanning V k J} (integral F k)

structure Products (F : Fam B.D) [Scene F] : Prop where
  rep (g : Sym) (x) : g • F.rep x = F.rep (g • x)
  scores : F.SweepFacts
  full {x y : Score2 F.Generic} (a : Apart x y) (i) :
    (F.free.axis i).lovasz (x+y : Score2 F.Generic) =
      (F.free.axis i).lovasz x + (F.free.axis i).lovasz y
  binary : Crossover.Sheet F
  thin : F.Splice

/-- For reading product theorems also on the one-width side.
See `Peel` for the optimizer dictionary, including
equality of sector-internal ascending slope with the ambient one. -/
structure Keeps (F : Fam B.D) [Scene F] (i : Bool) : Prop where
  ren (g : Sym) {x} (hx : F.Thin i x) : F.Thin i (g • x)
  window {n m} (a : FlagChain F.Generic n) (b : FlagChain F.Generic m)
    (ha : ∀ k, F.Thin i (a.cut k)) (hb : ∀ k, F.Thin i (b.cut k)) (s) :
    F.Thin i (Crossover.window a b s)
  add {X Y : Score F.Generic} (hx : F.ThinScore i X) (hy : F.ThinScore i Y) :
    F.ThinScore i (X + Y)

structure Shelf (c : Corners F) : Prop where
  loc : F.Localized
  focused : F.Focused
  pureBasis : PureBasis V
  grounded : V.Grounded
  foil : Foil V
  connects : Connects S
  family : ∃ R, Bibliography R c
  products : Products F
  keeps (i) : Keeps F i
  coefficient (a b : (S.pred Mat.one)ᵒᵈ) (ne : a < b) :
    ∃ W : Coeff.Window F, Border V ne W ∧
      ∃ (d : Corners W.fam), ∃ R, Bibliography R d

end OAI.NumberTheory.Langlands.BlochKato.Corpus

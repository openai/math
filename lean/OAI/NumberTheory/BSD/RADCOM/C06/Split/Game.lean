module
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Duel

/-!
# Conditioning in the two-anchor game (service)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet MeasureTheory TopologicalSpace
open scoped NNReal

variable {W : Coh} {G : Type} [MeasurableSpace G] {o : Root W G}

/-- Measured rectangular piece slope law. -/
def Duel.region (d : Duel o) (x x' y y' : W.G.Cut) (E : Set G) : SLaw :=
  cellLaw (d.l.B * d.r.B)
    ((x * y' ⊔ x' * y) ⊓ d.V.cut E)
    (x' * y' ⊓ d.V.cut E)

variable [Group G] [TopologicalSpace G] [CompactSpace G] [MetrizableSpace G]

/-- The game laws and the mixed conditioning estimate at maximal energy. -/
structure Root.Play (o : Root W G) : Prop where
  regular : o.game.Regular
  pad {d : Duel o} {P Q} : d.Valid → W.Bundle P → W.Bundle Q →
    (d.pad P Q).Valid ∧ o.game.law (d.pad P Q) =
      (W.r P * W.r Q).toNNReal • o.game.law d
  region {p} {d : Duel o} {x x' y y'} {E : Set G} :
    o.game.MaxLaw p → d.Valid → o.game.Matches p d →
    d.l.Inv x → d.l.Inv x' → x ≤ x' → d.r.Inv y → d.r.Inv y' → y ≤ y' →
    MeasurableSet E →
    d.region x x' y y' E =
      p E • (cellLaw d.l.B x x' * cellLaw d.r.B y y')

class GameTheory : Prop where
  play {W : Coh} [W.Strict] [W.Metric] [W.TensorCompat]
    {G : Type} [MeasurableSpace G] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MetrizableSpace G] [BorelSpace G]
    {o : Root W G} (h : o.Valid) : o.Play

end OAI.NumberTheory.BSD.RADCOM.Split

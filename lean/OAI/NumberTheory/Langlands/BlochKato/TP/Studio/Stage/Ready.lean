module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Deck
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Fast
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Compensates

/-!
# Ready for action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

structure Stage.Ready (S : Stage K) : Prop extends S.Primed where
  fast : S.P.Fast
  compensates : S.P.Compensates
  weft (U) : (S.F U).Weft
  elite (U) : (S.F U).Elite

lemma Stage.Ready.deck {S : Stage K} (h : S.Ready) (U) : S.P.Deck S.b (S.F U) :=
  ⟨h.weft U, h.loom U, h.boost U⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio

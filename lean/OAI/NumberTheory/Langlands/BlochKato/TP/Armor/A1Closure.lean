module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.A1Law
public import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fort
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Outfit
import OAI.NumberTheory.Langlands.ContactSumClosure
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.DisplacementRules

/-!
# A1 closure

Integration of ordinary movement.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Armor

open Studio

theorem fort {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [Stabilizers K] [HasContact K] [ArtinContact K]
    (r : Pixel.ReceiptAPI K) {S : Stage K} (h : S.Ready) : Fort S := by
  have : LocalContactSum := localContactSum
  exact outfit h (fun U => (h.elite U).chromatic r) (fun U => (h.elite U).shieldRule r)

theorem a1Law : A1Law := by
  constructor
  intros
  exact (fort ‹_› ‹_›).toStrong

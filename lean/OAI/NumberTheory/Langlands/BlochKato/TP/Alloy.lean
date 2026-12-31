module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Calx
public import OAI.NumberTheory.Langlands.BlochKato.TP.Archway
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Diag
public import OAI.NumberTheory.Langlands.BlochKato.TP.Grid.Heave
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.SpinRaw
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Veil

/-!
# Mixing and scalar action for Aura
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section
theorem OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Batch.alloySize (I : TP.Scale.Batch) :
    TP.Studio.QBatch I where
  finite _ := inferInstance
  qp := by simpa only [Nat.card_eq_fintype_card] using I.small

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
open Scale CX DC

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable (A : Aura K)

/-- Ink dust on a batch. -/
abbrev salt (I : Batch) := A.ink.dust I A.veil

structure Alloy : Prop where
  ink_ok : A.ink.OK
  heave : Grid.Heave A.veil
  stir (I : Batch) : (A.salt I).Stir (A.ink.spin I ink_ok)
  row (I : Batch) : (A.salt I).Row (A.ink.diag I)
  diag (I : Batch) (z : Zrows I) (hz : Batch.QEntries z) :
    A.ink.diag I z = (A.ink.spin I ink_ok).mix (I.diag z hz)

namespace Alloy
variable {A} (a : A.Alloy) (I : Batch)

/-- Dust bridge with spin. -/
abbrev raft : Hull A.Z I K := (a.stir I).raft

/-- Scaled dust with spin. -/
abbrev sky : Hull A.Z I K := (a.stir I).sky

/-- Row scalar action. -/
abbrev coef : Aqp I →+* (A.salt I).X.Op (A.salt I).X ∅ 0 :=
  (a.row I).coef

end Alloy
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura
end

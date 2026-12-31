module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Dial
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Spine.Market
public import OAI.NumberTheory.Langlands.BlochKato.TP.CMP.Sky

/-!
# The basic star kernel

Common inputs, including for arc recovery.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace OAI.NumberTheory.Langlands.BlochKato.TP.CMP

open Studio
open scoped DC

namespace Spine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
variable {S : Stage K} (J : Spine S)
variable {M N O : Coef} {X Y T : Test}

structure Live : Prop where
  r : Radiance S
  market : J.Market
  chord (M : Coef) : (S.F M).Chord
  op : J.album.Operates
  sky : J.album.Sky

end Spine
end OAI.NumberTheory.Langlands.BlochKato.TP.CMP

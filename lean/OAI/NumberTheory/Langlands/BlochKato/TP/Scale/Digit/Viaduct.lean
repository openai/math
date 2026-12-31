module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Viaduct.Bridge
import OAI.NumberTheory.Langlands.BlochKato.TP.TanShift.IceCover
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Zoom.Dose
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.Fulcrum

/-! # Closing the lattice digit bridge -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

open Filter
open scoped TargetRingTC

public theorem viaduct : Viaduct := by
  intro E T U I S A low X inst1 inst2 B W C ok eq v he mem
  exact onPitch_rungs (T.zoom U) I S A low W _ _ _
    (Eventually.of_forall fun n => ⟨ok n, (eq n).le⟩)
    he mem (U.ice_mono _) (fun hd => U.hz_bijOn_ice _ (zero_lt_one.trans_le hd.one_le))
    (T.spread_hz U I A) (T.spread_round U I A eq v)
    (fun hr => T.spread_ice U I A eq hr)

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pixel.Era
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip.Certify
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Sweep

/-! Wing closure, using pixel erasure. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open Echo Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

theorem wing (era : Pixel.EraAPI K) : API K where
  paid {I _ _ _ _ d x y l k} v ne dr use :=
    let t : Trip K I := ⟨d, x, y, l, k, 0⟩
    have h : t.Road := ⟨v, ne, dr⟩
    h.paid era use
  cold {I _ _ _ _ d x y l k} v ne dr use e :=
    let t : Trip K I := ⟨d, x, y, l, k, 0⟩
    have h : t.Road := ⟨v, ne, dr⟩
    h.cold era use e
  match_iff run _ _ h e M := run.criterion era h e M
  dial_ok := dial_ok
  track_ok := track_ok

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

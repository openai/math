module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.API
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.KitSource
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Morning
import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Shader.Good.HopClosure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

theorem cafeAPI [PeriodRings] (s : BKF.Source.{0}) : CafeAPI := by
  apply cafeAPI_of
  · intro p hp
    obtain ⟨L,W,t,w,_⟩ := s.tate p Unit
    exact ⟨L,t,w.under⟩
  · exact fun good vic => Shader.Good.hops good vic

end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP

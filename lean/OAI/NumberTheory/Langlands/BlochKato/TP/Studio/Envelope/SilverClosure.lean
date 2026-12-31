module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope.Silver
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Majorant
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Nonover

/-!
# Discharge envelope geometry
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

public section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

theorem silver : Silver := by
  exact {
    total P _ hb hI d := QBatch.qp_total P hb hI d
    uniform := Packets.uniform_majorant
    extend := fun P _ _ hx hy hd ↦ by
      obtain ⟨p,hp,q,hq,hle,hle',_,hd'⟩ := P.h_disjoint hx hy
      exact ⟨p,hp,q,hq,hle,hle',hd' hd⟩
  }

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envelope

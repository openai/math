module

public import OAI.NumberTheory.Langlands.BlochKato.TransverseAPI.TransverseAPI
import OAI.NumberTheory.Langlands.BlochKato.Transverse.TransverseFinish
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato

theorem transverseAPI : TransverseAPI := by
  exact @Transverse.finish Section.Closed.basic Section.Closed.axis Section.Closed.rr
    Section.Closed.ordinary Section.Closed.room Section.Closed.sun
    Section.Closed.energy Section.Closed.point

end OAI.NumberTheory.Langlands.BlochKato

module

public import OAI.GroupTheory.Langlands.GC.Tate.Absolute
import OAI.GroupTheory.Langlands.GC.Tate.Frobenius
import OAI.GroupTheory.Langlands.GC.GlobalClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

public section

noncomputable section

namespace OAI.GroupTheory.Langlands.GC.Tate

open NumberTheory.Langlands

theorem absolute : Absolute := by
  exact @absolute_of globalPT PNT.frobeniusDensity

end OAI.GroupTheory.Langlands.GC.Tate

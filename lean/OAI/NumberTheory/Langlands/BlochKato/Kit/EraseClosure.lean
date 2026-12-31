module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.EraseAPI
import OAI.NumberTheory.Langlands.BlochKato.Assembly.Here
import OAI.NumberTheory.Langlands.BlochKato.Erase
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Kit

theorem eraseAPI : EraseAPI := by
  let := Assembly.deck
  open scoped Section.Closed in exact erase_api

end OAI.NumberTheory.Langlands.BlochKato.Kit

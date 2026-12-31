module

public import OAI.NumberTheory.Langlands.BlochKato.Cart.Free
public import OAI.NumberTheory.Langlands.BlochKato.StabilizeAPI
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.SweepAPI
import OAI.NumberTheory.Langlands.BlochKato.Cart.FreeExact
import OAI.NumberTheory.Langlands.BlochKato.Section.Closed.Closure

/-!
# Closure: cart free degrees
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Cart

open Section

public theorem freeAPI [Fam.SweepAPI] [StabilizeAPI] : FreeAPI := by
  open scoped Closed in exact freeAPI_of

end OAI.NumberTheory.Langlands.BlochKato.Cart

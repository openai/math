module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.Patron
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.LatticeModifications.SealSpec
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Icarus.WickProof
import OAI.NumberTheory.Langlands.LatticeModifications.ZenithLaw.CloseNoon

/-!
# Preparing the wire-unit crop
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure

open LatticeModifications Icarus

theorem wickKit [Serre.Available.{0}] [CastLaw] [CanvasLaw] [SealLaw] :
    WickKit := by
  let := ZenithLaw.proved
  exact { prepared y f _ := Wick.prepared y f }

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Closure

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.Resolve
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.CloseResolve
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-! Resolution closure -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera
open LatticeModifications

public theorem ResolveLaw.proved : ResolveLaw := by
  exact @resolveLaw _ _ Shuttle.ticketLaw

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.PadAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.DeckAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI

/-!
# Bundled inputs

Component APIs: process, gates and independent pads, scalar increment.
Engine: in addition, raw law & assembly theorem.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal

class Parts : Prop where
  helpers : Helpers
  proc : Process
  nu : Bose.NuAPI
  gate : GateAPI
  deck : DeckAPI
  strip : StripAPI
  increment : IncrementAPI
  pad : Pad.Law

attribute [instance] Parts.helpers Parts.proc Parts.nu Parts.gate Parts.deck
  Parts.strip Parts.increment Parts.pad

/-- The addendum to CoreLaw (as a conditional). -/
def Addendum : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
    [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)]
    (D : Stage p N κ), Assembly.CoreLaw D.rawData → PlusLaw D

class Engine : Prop extends Parts where
  exactAdd : ExactAddAPI
  raw : RawLaw
  assembly : Assembly.Theorem

attribute [instance] Engine.exactAdd Engine.raw Engine.assembly

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

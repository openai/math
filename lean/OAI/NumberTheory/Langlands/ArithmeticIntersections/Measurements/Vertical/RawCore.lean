module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ExactAddAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.ScalarAPI
public import OAI.NumberTheory.Langlands.Bose.NuAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.RawBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.Outer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Add

/-!
# Raw core law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal

theorem exactAddAPI [GateAPI] : ExactAddAPI where
  add := Supply.add

/-- Core assembly law. -/
theorem coreLaw [Process] [Helpers] [GateAPI] [IncrementAPI] [Bose.NuAPI]
    {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
    [Nontrivial N] [Finite L] [∀ n, Finite (Ls n)] (D : Stage p N κ) :
    Assembly.CoreLaw D.rawData := by
  let := exactAddAPI
  let : Assembly.BaseLaw D.rawData := World.base World.isClosed_secured
  exact { increment _ := World.increment_ray
          vertical hx _ hc := World.vertical hx hc }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

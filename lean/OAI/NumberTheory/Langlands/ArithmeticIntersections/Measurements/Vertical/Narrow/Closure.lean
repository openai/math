module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Club
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Engine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.WideClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Members

/-!
Narrow closure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

theorem sound [Engine] [Nontrivial N] (A : Family p N κ) : Sound A := by
  have := narrowWide A
  exact sound_of_wide A

theorem club [Engine] [VerticalSystem] [VenueAPI] [ResidentAPI]
    [Nontrivial N] (A : Family p N κ) [Sound A] : Club A := by
  exact club_proof A

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Upgrade
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentDefs

/-!
# Residence of upgrades
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

namespace World

variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}

/-- Cost of a passive state in a world is at most this much. -/
def Permit (w : World D) (x : ∀ n, State (D.c n).D.data (Ls n)) (d : ℝ) : Prop :=
  ∀ r : ℝ, d < r → ∀ᶠ n in D.U, Through (D.c n) (D.bg n) (w.k n) (x n).val r

/-- A world can absorb the state without cost. -/
def Allows (w : World D) (x : ∀ n, State (D.c n).D.data (Ls n)) : Prop :=
  w.Permit x 0

end World

open VerticalSystem

/-- The upgrades here are resident. -/
class ResidentAPI [VerticalSystem] : Prop where
  resident_upgrade {p : ℕ} [Fact p.Prime] {N L : Type} [Nontrivial N] [Finite L]
      (c : LocalScene p N) (P : UpgradeProgram p L) (a : Apt N) (t r b) :
    Resident c (upgrade c P a t r b)

export ResidentAPI (resident_upgrade)


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Waters
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero.Covenant

/-!
# Passage for sensor buyers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

open LatticeModifications

variable {F : Type} [Field F] [NumberField F] {g : Config F}
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

open Supply Emission Pair Illum Cuisine Anchor
open Windrose Windrose.Air

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}] [DG.Db.Law]
variable {q p : Pole g K} {b : Spark g} {a : Pilot q p}
variable {A : Air g K} {e : A.Spool}

local notation "M" => Plaque g.setup

abbrev booth (A : Air g K) : BoothEra g K A.f :=
  ⟨A.mode,A.bureau,A.buttons⟩

abbrev Rates (g : Config F) := PIT.Qty → Plaque g.setup → ℝ

/-- Era passport. Note that the fee assertion is only needed here at the
principal lot of this buyer. -/
def passport (B : Brokers A b) (l : ℚ) (fee : Rates g) : Stamp (booth A) q :=
  fun p a _ i r =>
    (B q p a).pay (base b a) = fee ∧
    ∃ extra pass, (B q p a).Issued (base b a) ⟨extra,i,pass⟩ r ∧ pass.card.g = l

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Aero

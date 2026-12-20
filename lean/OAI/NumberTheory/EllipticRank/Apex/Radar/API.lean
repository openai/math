module
public import OAI.NumberTheory.EllipticRank.Apex.Radar.Surface
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Wind Set Filter
open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] {A : Problem ι}
variable {S : Scene} {a : Chart S ι} {B : Beacon A a} {g : B.Good} {C : B.Coast}

variable {K α : Type} [Field K]

open Mist
namespace Beacon
open scoped Pointwise

variable [NumberField K] [Finite α] [Nonempty α] {P : Cabin C α} {d : ℝ}
variable {H : Config.Costs S K} {v : FinEmb K two} {R : Arena H v}

variable [Fintype A.Wire]

def toll (B : Beacon A a) := ∑ i, B.depth i * (Real.log 2 * (A.color i).mass)

/-- Comparison: reading `air` bits (`Out`) gives credit relative to a
baseline (cost to read `In`, i.e. further read inputs, minus toll).
For base configurations including suitable taps; with arbitrary positive error. -/
def Radar (H : Config.Costs S K) (v : FinEmb K two) (C : B.Coast) :=
  ∀ p, B.J.credit - B.toll > p →
  ∃ (d : ℝ) (t : A.Wire → ℝ), 0 < d ∧ (∀ i, 0 ≤ t i) ∧
  ∀ {α : Type} [Finite α] [Nonempty α] (P : Cabin C α) (c : Config S K α), c.Valid →
    P.Shield d c → P.Back t c →
    H.cost (.fin ⟨two,v⟩) (c + P.In K) + p ≤ H.cost (.fin ⟨two,v⟩) (c + P.Out K)

end Beacon
end OAI.NumberTheory.EllipticRank.Apex

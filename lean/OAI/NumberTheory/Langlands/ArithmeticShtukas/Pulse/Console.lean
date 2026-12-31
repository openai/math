module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.House
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Periscope

/-!
# Sky feeding each arena
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

section
open MeasureTheory EN Lab ArithmeticIntersections.Meters Digit

variable {Ω : Type} {G : Geo finiteKit} {H : Ω → Geo finiteKit} {p : Nat.Primes}

/-- Relay by evaluating ordinary meter states. -/
def Relay (M : PhysicalModel p G) (F : ∀ i, PhysicalModel p (H i))
    (reg : ∀ {A}, State G A → Prop)
    (π : ∀ i {A}, State G A → State (H i) A) : Prop :=
  ∀ (D : ALab finiteKit) [PPower p D] (U), (physical p D).valid U →
    reg (M.read D U) ∧ ∀ i, π i (M.read D U) = (F i).read D U
end

open EN Lab ArithmeticIntersections Meters LatticeModifications Compression

variable {B : Base} {N : Sky finiteKit B.R} {E : GField}

def house (E : GField) (P : PlaceTower) (F : Meter B N) (w : ℝ)
    (M : ∀ p, PhysicalModel p (N.loc (B.prime p))) : House B N E :=
  { P, w, meter := F
    loc := fun j => ⟨fun D U => N.res _ ((M j.1).read D U)⟩ }

/-- Relay to sector furniture in a house. -/
structure House.Lit (H : House B N E) : Prop where
  player (p i) : Player (H.meter p i) H.w
  relay (j : Post E) : Relay (H.loc j)
    (fun i : (spot B j.2).Eval => H.meter j.1 (i.expand (B.prime j.1))) N.reg (N.periscope (B.prime j.1))
  good : H.D.Good
  rate : HasRate N.gen H.w

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

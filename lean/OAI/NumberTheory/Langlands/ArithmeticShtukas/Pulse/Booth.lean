module

public import OAI.NumberTheory.Langlands.EN.HeatSplitAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Duet
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.FoldAPI
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Scene.SceneDigit

/-!
# Tests at one sector
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse


open EN Lab ArithmeticIntersections.Meters LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField} {p : Nat.Primes}
  {G : Geo finiteKit} {M : PhysicalModel p G}
  {P : PlaceTower} {A : Lab finiteKit}
  {s : Scene ι E κ} {z : Watch s.Λ A} {v : AbovePrime E p}
  {b b' : GL ι ℚ_[p.val]} {w t : ℝ}

namespace Scene

/-- Enough feeder for this sector. -/
def Even (s : Scene ι E κ) (z : Watch s.Λ A) (v : AbovePrime E p) : Prop :=
  ∃ b, s.Screen v b ∧ z.Even b

/-- Struck at this duration. -/
def Rings (s : Scene ι E κ) (P : PlaceTower) (v : AbovePrime E p)
    (M : PhysicalModel p G) (z : Watch s.Λ A) (t : ℝ) : Prop :=
  ∃ b, s.through P v b t ∧ Struck (s.sample P v M z b t)

/-- Observation at this duration. -/
def Spoken (s : Scene ι E κ) (P : PlaceTower) (v : AbovePrime E p)
    (M : PhysicalModel p G) (z : Watch s.Λ A) (t : ℝ) (y : State G A) : Prop :=
  ∃ b, s.through P v b t ∧ s.plays P v M z b t y

end Scene
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

/-!
## Common hypotheses for the one-sector analysis
-/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

open EN Lab

/-- Background APIs around digit observations. -/
class Studio : Prop where
  played : _root_.OAI.NumberTheory.Langlands.LatticeModifications.PlayedAPI
  lens : PlaceTower.LensAPI
  duets : Duets
  splits : HeatSplitAPI
  fold (p : ℕ) [Fact p.Prime] : FoldAPI p

attribute [scoped instance] Studio.fold Studio.played Studio.lens Studio.duets Studio.splits

open EN Lab ArithmeticIntersections.Meters LatticeModifications Period

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {E : GField} {p : Nat.Primes}
  {G : Geo finiteKit} {M : PhysicalModel p G}
  {P : PlaceTower} {A : Lab finiteKit}
  {s : Scene ι E κ} {z : Watch s.Λ A} {v : AbovePrime E p}
  {b b' : GL ι ℚ_[p.val]} {w t : ℝ}

structure Booth (s : Scene ι E κ) (_P : PlaceTower) (v : AbovePrime E p)
    (M : PhysicalModel p G) (w : ℝ) : Prop where
  player : Player M w
  good : s.Good v

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse

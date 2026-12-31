module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthClocks
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdPacketFIndex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SenseProbe
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.SendSpot

/-!
# Scalar feedback programs

Real-linear reply at the level of memory reads, detector samples,
and drive/memory coefficients. In use we also require the program
to be zero on unallocated drives (`Reserved`). Batch shift invariance
gives periodic programming. See Bus.1.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

set_option autoImplicit false

open Ep (FIndex B K)
variable [Epoch]

abbrev In := FIndex ⊕ (Probe × Bool)
abbrev Out := FIndex ⊕ Spout
abbrev Reply := (ℤ → In → ℂ) → ℤ → Out → ℂ

def Lag [Cur] (d : ℤ) : Prop :=
  B ≤ 5*d ∧ d ≤ 20*B

structure Proper [Cur] (R : Reply) : Prop where
  linear : IsLinearMap ℝ R
  period : ∀ f j, R f (j+B) = R (fun i => f (i+B)) j
  delay : ∀ f g j, (∀ i, Lag (j-i) → f i = g i) → R f j = R g j

/-- Admissible program. The cheap bound is in pricing on scalar coefficients,
i.e. memories, drives, sensor readings all in external units. -/
structure Valid (R : ℋ Reply) : Prop where
  proper : Ev (Proper R)
  bound (f : ℋ (ℤ → In → ℂ)) (hf : ∀ (i : ℋ ℤ) (p : ℋ In), K.Bd 0 (f i p))
      (j : ℋ ℤ) (o : ℋ Out) : K.Bd (10^6) (R f j o)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Bus

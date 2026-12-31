module

public import Mathlib

/-!
# Gaussian Newtonian survival as a universal halting probability
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace OAI.MathematicalPhysics.NewtonianGravity

abbrev V (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Config (ι : Type) (d : ℕ) := ι → V d
abbrev Phase (ι : Type) (d : ℕ) := Config ι d × Config ι d
abbrev Mass (ι : Type) := ι → ℝ

end OAI.MathematicalPhysics.NewtonianGravity

open OAI.MathematicalPhysics.NewtonianGravity (V Config Phase Mass)

namespace OAI.MathematicalPhysics.NewtonianMotion

/-- Collision-free Newtonian motion in units with G = 1. The state consists
of positions and velocities. The diagonal summand vanishes. -/
def IsNewtonianMotion {n d : ℕ} (m : Mass (Fin n)) (z : Phase (Fin n) d)
    (I : Set ℝ) (f : ℝ → Phase (Fin n) d) : Prop :=
  f 0 = z ∧ ∀ t ∈ I, Function.Injective (f t).1 ∧
    HasDerivAt f ((f t).2, fun i =>
      ∑ j, m j • ((‖(f t).1 j - (f t).1 i‖ ^ 3)⁻¹ • ((f t).1 j - (f t).1 i))) t

/-- A prefix-free partial function with a recursively enumerable graph.
The code of a program is the list of its bits as natural numbers. -/
structure PrefixMachine where
  outputs : List Bool → ℕ → Prop
  enumerable : REPred fun n => ∃ (p : List Bool) (i : ℕ),
    Encodable.encode (p.map Bool.toNat, i) = n ∧ outputs p i
  prefix_free : ∀ ⦃p q i j⦄, outputs p i → outputs q j → p <+: q → p = q ∧ i = j

def PrefixMachine.halts (U : PrefixMachine) (p : List Bool) := ∃ i, U.outputs p i

/-- A fixed prefix simulates each machine, including non-halting inputs. -/
def PrefixMachine.Universal (U : PrefixMachine) : Prop :=
  ∀ V : PrefixMachine, ∃ c : List Bool,
    (∀ p i, U.outputs (c ++ p) i ↔ V.outputs p i) ∧
    (∀ p, p <+: c → U.halts p → p = c)

open Classical

/-- For each choice of position or velocity coordinate, there is a universal
prefix machine whose halting probability equals the probability of survival
to time one under independent standard Gaussian launches. For every output w,
its weight is the joint probability of survival and decoding w from that
coordinate at time one. -/
theorem gaussianHaltingProbability {n d : ℕ} (hn : 6 ≤ n) (hd : d = 2 ∨ d = 3)
    (velocity : Bool) (i : Fin n) (j : Fin d) :
    let g := Measure.pi fun _ : Fin n => ProbabilityTheory.stdGaussian (V d)
    let μ := g.prod g
    let survives := fun z f => IsNewtonianMotion (fun _ : Fin n => 1 / (n : ℝ))
      (d := d) z (Icc 0 1) f
    let decode := fun x : ℝ => padicValNat 2 (Nat.log 2 (Nat.log 2 ⌊|x|⌋₊))
    ∃ U : PrefixMachine, U.Universal ∧
      μ.real {z | ∃ f, survives z f} =
        ∑' p, (if U.halts p then (2⁻¹ : ℝ) ^ p.length else 0) ∧
      ∀ w, μ.real {z | ∃ f, survives z f ∧
        decode ((if velocity then (f 1).2 else (f 1).1) i j) = w} =
          ∑' p, if U.outputs p w then (2⁻¹ : ℝ) ^ p.length else 0 := by
  sorry

end OAI.MathematicalPhysics.NewtonianMotion

module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Rotor.PreludeRotor

/-!
# Rays around compact samples
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX

open Real (log exp)

variable {K : Type} [Group K] [TopologicalSpace K]
  {p : ℕ} [Fact p.Prime] {J : Type} [Fintype J] [DecidableEq J]

def rayLag (n : ℕ) : ℝ := log n ^ 10
def rayErr (n : ℕ) : ℝ := exp (-(log n ^ 8))

def rayL (r : Rotor K p J) (n : ℕ) (t : ℝ) (z : TimeGroup K) : Prop :=
  |z.1.toAdd - t| ≤ rayErr n ∧
  ∀ j k, |r.U z.2 j k - (1 : Matrix J J ℝ) j k| ≤ rayErr n

def rayR (r : Rotor K p J) (n : ℕ) (t : ℝ) (v : K) (z : TimeGroup K) : Prop :=
  |z.1.toAdd - (t - rayLag n)| ≤ rayErr n ∧
  ∀ j k, |r.U (z.2⁻¹) j k - r.U v j k| ≤ rayErr n

end OAI.NumberTheory.Langlands.BlochKato.TP.CX

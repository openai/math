module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Flash
public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Dais
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Tableau
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Lamp

/-!
# Finite Y-game data
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

open ED Y Scale Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d]
variable (A : Aura K) (R : Rates K) (χ : Chime K d)

/-- Permissible marker input. -/
def OnPitch (p : d → GaussRat) : Prop :=
  χ.wt (GaussRat.toComplex ∘ p) = 1

def Ensemble {ι : Type} [Fintype ι] (p : ι → d → GaussRat) : Prop :=
  ∀ c : ι → ℚ,
    χ.wt (GaussRat.toComplex ∘ (∑ i, c i • p i)) = ∑ i, (c i : ℝ) ^ 2

abbrev shot (n : ℕ) : Type := A.D.scalar (mg n)

abbrev batting (z : ℕ) (lamp : A.Lamp) (n : ℕ) :
    Board K (d → GaussRat) A.E (A.shot n) (A.face n) :=
  dais χ R A.b z (mg n) (A.D.X (dark n)) (lamp.thin (mg n)) (A.dye.low (mg n))

structure Rink where
  z : ℕ
  lamp : A.Lamp
  k : Knobs
  play (n : ℕ) : (A.batting R χ z lamp n).Moves
  laws (n : ℕ) : (A.batting R χ z lamp n).Laws k (play n)

namespace Rink

variable {A R χ} (r : A.Rink R χ)

def active (x : ℕ) : Prop := x ≠ r.z ∧ A.b x = 1

abbrev round (n : ℕ) := A.batting R χ r.z r.lamp n

abbrev hit (n x : ℕ) (p : d → GaussRat) (v : Place ℚ) (h : ℝ) :
    A.shot n →ₗ[A.E.R] A.face n :=
  r.play n x p (flash n) v h

end Rink
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura

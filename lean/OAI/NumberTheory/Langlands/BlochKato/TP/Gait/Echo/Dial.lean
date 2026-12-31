module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Radar
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Envoy

/-!
# Frequency and edge metadata
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

open Studio

open Scale Filter

variable [Burst]

def Juiced (p : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∀ᶠ n in uf.f, n ≤ 10 * p n ∧ p n ≤ n ^ d

def Factor (p : ℕ → ℕ) : HZ :=
  uf.cls fun n => (factor (p n) : ℤ)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {I : ℕ → Type}

variable (K I) in
structure Dial where
  x : ℕ
  y : ℕ
  p : ℕ → ℕ
  index : HB I
  e : ∀ n, I n → Seam K
  E : HS I K

namespace Dial

variable (D : Dial K I)

/-- Axis pair, frequency and edge are eligible here. -/
structure OK : Prop where
  ne : D.x ≠ D.y
  juiced : Juiced D.p
  draw : Draw D.index (fun n _ => (D.p n : ℝ))
  edge : Draw D.E D.e
  dab : ∃ c, D.E.Dab c 0.06 (D.index ^ 2)

abbrev cut : HD I K := seam D.x D.y D.E

abbrev fee (S : Finset (Place ℚ)) : HD I K :=
  mark D.x (HP.stamp S (D.index ^ cost))

abbrev span {J : Type} (r : Radar K J) (n : ℕ) (i : I n) :=
  r.span (D.p n) (D.e n i)

end Dial

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo

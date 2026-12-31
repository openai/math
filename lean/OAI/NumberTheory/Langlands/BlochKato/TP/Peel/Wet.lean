module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Postage
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Blip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cadre.Pigment.Hue

/-!
# AV Peel: Blip contract

For P9 TP.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peel

open scoped Gait.Echo.Low

open scoped NNReal
open Studio Gait

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable {J : Type} [Fintype J]

/-- Paid move at the given pulse modulus.
Each output row has a test box v. Both lower boxes shave the same
x prefix from v. -/
def Wet (r : Echo.Radar K J) (D : Cadre K) (dye : D.Pigment)
    (d : ℕ →₀ Pole K) (x y n h : ℕ) (e : Seam K) (m : ℕ) [NeZero m]
    (gx gy : J → D.M (Coef.pair m)) : Prop :=
  ∀ i, ∃ (v : ℕ →₀ Pole K),
    (∃ a b, Stamp a ((n:ℝ)^5) ∧ Stamp b 0 ∧
      v = d + Finsupp.single x a + Finsupp.single y b) ∧
    (∀ j, 0 ≤ D.b j + Pole.width (v j)) ∧
    ∃ ε ∈ dye.low m v (Echo.factor n * Real.exp (n/10:ℝ)),
      let g := v - Finsupp.single x (ink K ((h:ℝ) + (n:ℝ)^5))
      Echo.Blip r D (Coef.pair m) x y n e g g v i (gx i) gy ε

end OAI.NumberTheory.Langlands.BlochKato.TP.Peel

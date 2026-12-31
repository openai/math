module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Mint
public import OAI.NumberTheory.Langlands.BlochKato.SR.Layer
public import OAI.Analysis.Langlands.WeakMean

/-!
# Fleets of mints

Paper 9. Transfer of Legendre calculus through recovery.
A fleet recovers deck data and can also weakly recover particular
thermal and solar observations.

Units convention:
* Mints in a fleet work in fixed target units.
* Their pair is used with a constant UR scale, to recover a pair
  living in the device's native space. This scale compensates
  the device conversion to target units.
* Thermal observations, solar recovery and intercepts use
  target units throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR

open Analysis.Langlands

open Filter _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {M : Age.Score G} {Ω : Type} [MeasurableSpace Ω]
  {μ : Measure Ω} {lab : Ω → TimeGroup G}

namespace Mint

variable (B : Mint M μ lab)

/-- Price subtracted from intercept in computing earnings. -/
def deduction (f : Age G) (m : B.Edit) : ℝ :=
  B.pay f fun ω =>
    M.r f (lab ω) * (halfDist (m ω) 0 / f (lab ω) ^ 2)

/-- Local J increment. -/
def inc (m : B.Edit) (x y : B.X) (ω : Ω) : ℝ :=
  (B.P ω).J (m ω) y - (B.P ω).J (m ω) x

end Mint

variable (M μ lab)

/-- Fleet recovering a space X. -/
structure Fleet (X : Type) [PseudoMetricSpace X] where
  I : Type
  U : UFrame I
  B : I → Mint M μ lab
  path : UltraRealization U X (fun i => (B i).X)

variable {M μ lab}


namespace Fleet

variable {X : Type} [PseudoMetricSpace X] (F : Fleet M μ lab X)

/-- Baseline recovery. Conversion c from X distance to target units. -/
structure Ready (d : DegreePair X) (c χ : ℝ) : Prop where
  law i : (F.B i).Law
  scale i : F.path.scale i = c⁻¹
  grades : ∃ ch cv, F.path.RecoversPair d (fun i => (F.B i).d) ch cv
  intercept : Lower F.U.f (fun i => (F.B i).χ) χ

/-- Recovery of squared solar distance D. -/
def Sees (f : Age G) (D : X → X → Ω → ℝ) : Prop :=
  ∀ x y, WeakMean.Weak F.U.ultra (fun i => (F.B i).bill)
    (fun i ω =>
      dist ((F.B i).solar f (F.path.rep x i) ω) ((F.B i).solar f (F.path.rep y i) ω) ^ 2)
    (D x y)

/-- Recovery of a thermal prescription.
* N target squared distance, error ε f²
* χ lower bound for intercept
* j target local increments
-/
def Swims (f : Age G) (N : Ω → ℝ) (ε χ : ℝ) (j : X → X → Ω → ℝ) : Prop :=
  ∃ (m : ∀ i, (F.B i).Edit) (a : F.I → ℝ),
    (∀ᶠ i in F.U.f, (F.B i).Earn f (m i) (a i - (F.B i).deduction f (m i))) ∧
    Lower F.U.f a χ ∧
    (∀ δ : ℝ, 0 < δ → ∀ᶠ i in F.U.f, ∀ᵐ ω ∂μ,
      |dist (m i ω) 0 ^ 2 - N ω| ≤ (ε + δ) * f (lab ω) ^ 2) ∧
    (∀ x y, WeakMean.Weak F.U.ultra (fun i => (F.B i).bill)
      (fun i => (F.B i).inc (m i) (F.path.rep x i) (F.path.rep y i))
      (j x y))

end Fleet

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}

/-- Recovery of a device. -/
structure Device.Sails (D : Device R) (F : Fleet R.M D.μ D.label D.X) : Prop where
  ready : F.Ready D.d D.scale D.χ
  sees {f} : R.Tile f →
    F.Sees f fun x y ω => (f (D.label ω) * D.solar f x y ω) ^ 2
  swims {f N ε χ b} : R.Tile f → Continuous N → D.Hot f N ε χ b →
    F.Swims f (fun ω => f (D.label ω) ^ 2 * N (D.label ω)) ε χ
      (fun x y ω => f (D.label ω) * b x y ω)

/-- Property sufficient for Legendre closure. -/
def Device.Ripe (D : Device R) : Prop := ∃ F, D.Sails F

end OAI.NumberTheory.Langlands.BlochKato.SR

module

public import OAI.NumberTheory.Langlands.FramedDefs
public import OAI.NumberTheory.Langlands.Witt.FrameResidue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Degree of frames, via reduction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Fr

open Matrix Digit LatticeModifications.Period

variable {p : ℕ} [Fact p.Prime] {ι κ : Type}
local notation "A" => AinfC p
local notation "R" => FrameC p


open MeasureTheory

/-- Valuation after reduction (for units). -/
def ord (x : R) : ℤ :=
  sInf {i | (Witt.Frame.red _ _ x).digit i ≠ 0}

variable [Fintype ι] [DecidableEq ι]

/-- Degree: valuation of the reduced determinant. -/
def deg (x : Fr p ι) : ℤ := ord x.val.det

/-- Integrated degree. -/
def height (M : ℝ → Fr p ι) : ℝ :=
  ∫ u in slit p, (deg (M u) : ℝ)

/-- Integrated degree relative to rational top. -/
def rate (g : GL ι ℚ_[p]) (M : ℝ → Fr p ι) : ℝ :=
  height M - (deg (rat g) : ℝ) * logP p

end OAI.NumberTheory.Langlands.Fr


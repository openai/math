module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.DetNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# A shell-regularity hypothesis

For discrete-series blocks in parabolic induction: square-integrability of coefficients
on dyadic shells of the determinant, yielding an isometric realization on any one shell.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Arch

open MeasureTheory

variable {n : ℕ} {K : Type} [CommRing K] [TopologicalSpace K] [UnitVol K]

/-- Shell of matrices of determinant norm in `[a, 2a)`. -/
def shell (a : ℝ) : Set (MGL n K) := MGL.detNorm ⁻¹' Set.Ico a (2 * a)

/-- Having an isometric coefficient realization on each shell via a fixed functional. -/
def ShellRegular [MeasurableSpace (MGL n K)] (μ : Measure (MGL n K))
    (π : HilbRep (MGL n K)) : Prop :=
  ∃ T : π →L[ℂ] ℂ, ∀ (v : π) (a : ℝ), 0 < a →
    (∫ g in shell a, ‖T (π.ρ g v)‖ ^ 2 ∂μ) = ‖v‖ ^ 2

end OAI.NumberTheory.Langlands.Arch
